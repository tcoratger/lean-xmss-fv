"""leanXMSS in Python, used by gen.py to make the EVM test vectors. It is not the specification: that is
formal/Scheme/Spec.lean, which this file follows definition by definition. `keygen_range` makes a pruned
key, over a range of leaf indices, the subtrees outside it replaced by surrogate nodes; it is outside the
specification, whose key, over every leaf index, hashes 2^32 one-time keys. `python3 evm/xmss.py` signs
and verifies one message with a key over 2^10 leaf indices, in a few minutes."""

N = 20                  # bytes of a hash value, of the public parameter and of the randomizer
V, W, T = 80, 4, 160    # WOTS+C: V chains of W positions (2-bit digits), digits of sum T
H = 32                  # the height of the tree: 2^32 one-time keys
MSG_LEN = 40            # bytes of a message
SIG = 4 + N + V * N + H * N     # leaf index, randomizer, chain values, path: 2,264 bytes
ATTEMPTS = 2**32        # the signer's search stops after this many randomizers
TAG = b"leanXMSS"
CONTEXT = b"leanXMSS:160-v1" + bytes(3)     # 18 bytes: "leanXMSS:160-v1" || 0^3 (see Spec.lean)
FRAME = b"\x00\x12" + CONTEXT   # FIPS 205's framing of a message under a context: 0x00 || len(CONTEXT) || CONTEXT

# Address types. 0, 1, 2 and 5 are FIPS 205's.
CHAIN, WOTS_PK, TREE, WOTS_PRF, SURROGATE, KEYS = 0, 1, 2, 5, 8, 9


# Keccak-f[1600] and the two sponges over it (rate 136 bytes): Keccak-256 (Ethereum's) and SHAKE256.

def tables():
    rc, r, rho, x, y = [], 1, [], 1, 0
    for t in range(24):
        c = 0
        for j in range(7):
            r = ((r << 1) ^ ((r >> 7) * 0x71)) % 256
            if r & 2:
                c ^= 1 << ((1 << j) - 1)
        rc.append(c)                                            # the round constant
        x, y = y, (2 * x + 3 * y) % 5
        rho.append((x + 5 * y, (t + 1) * (t + 2) // 2 % 64))    # where lane t of the cycle goes, and its rotation
    return rc, rho


RC, RHO = tables()
MASK = 2**64 - 1
CHI = [((i + 1) % 5 + i // 5 * 5, (i + 2) % 5 + i // 5 * 5) for i in range(25)]


def keccak_f(s):
    """The permutation, on 25 lanes of 64 bits: lane (x, y) is s[x + 5 y]."""
    for rc in RC:
        c = [s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^ s[x + 20] for x in range(5)]
        d = [c[x - 1] ^ (c[x - 4] << 1 | c[x - 4] >> 63) & MASK for x in range(5)]
        s = [s[i] ^ d[i % 5] for i in range(25)]                              # theta
        lane = s[1]
        for to, r in RHO:
            lane, s[to] = s[to], (lane << r | lane >> (64 - r)) & MASK         # rho and pi
        s = [s[i] ^ ~s[j] & s[k] for i, (j, k) in enumerate(CHI)]             # chi
        s[0] ^= rc                                                            # iota
    return s


def sponge(data, suffix, length):
    data += bytes([suffix]) + bytes(-(len(data) + 1) % 136)
    data = data[:-1] + bytes([data[-1] | 0x80])
    s = [0] * 25
    for at in range(0, len(data), 136):
        for i in range(17):
            s[i] ^= int.from_bytes(data[at + 8 * i:at + 8 * i + 8], "little")
        s = keccak_f(s)
    out = b"".join(x.to_bytes(8, "little") for x in s[:17])
    while len(out) < length:        # an output longer than a block: one more permutation for each 136 bytes
        s = keccak_f(s)
        out += b"".join(x.to_bytes(8, "little") for x in s[:17])
    return out[:length]


def keccak256(data):
    return sponge(data, 0x01, 32)


def shake256(data, length):
    return sponge(data, 0x1F, length)


# Hashes

def be32(x):
    return x.to_bytes(4, "big")


def adrs(typ, keypair=0, word2=0, word3=0):
    """The 22-byte compressed address of FIPS 205 (ADRSc, Section 11.2) at layer 0 and tree 0: layer (1 byte),
    tree (8), type (1), then the key pair and the two words (4 each), big-endian."""
    return bytes(1) + bytes(8) + bytes([typ]) + be32(keypair) + be32(word2) + be32(word3)


def th(P, address, x):
    return keccak256(P + address + x)[:N]


def secrets(P, S, count, address):
    """`count` secrets from one SHAKE256 call, N bytes each, in order."""
    return chunks(shake256(P + address + S, count * N), N)


def chunks(x, size):
    return [x[i:i + size] for i in range(0, len(x), size)]


def keys(S, first=0, last=2**H - 1):
    """P and SK.prf, from one SHAKE256 call: the tag, four zero bytes and the key's first and last leaf index in P's
    place (every leaf index for the specification's key), the address of type KEYS, the seed."""
    o = shake256(TAG + bytes(4) + be32(first) + be32(last) + adrs(KEYS) + S, N + 32)
    return o[:N], o[N:]


# WOTS+C: the one-time key at leaf index e

def chain(P, e, i, value, start, stop):
    for j in range(start, stop):
        value = th(P, adrs(CHAIN, e, i, j), value)
    return value


def wots_secrets(P, S, e):
    return secrets(P, S, V, adrs(WOTS_PRF, e))


def wots_pk(P, S, e):
    ends = [chain(P, e, i, x, 0, W - 1) for i, x in enumerate(wots_secrets(P, S, e))]
    return th(P, adrs(WOTS_PK, e), b"".join(ends))


def digits(P, root, e, m, R):
    """The V digits of the digest of m at leaf index e under the randomizer R, two bits each, most significant
    first in each byte."""
    d = keccak256(R + P + root + FRAME + m + be32(e))
    return [d[i // 4] >> (6 - 2 * (i % 4)) & 3 for i in range(V)]


def wots_pk_from_sig(P, root, e, m, R, values):
    x = digits(P, root, e, m, R)
    if sum(x) != T:
        return None
    return th(P, adrs(WOTS_PK, e), b"".join(chain(P, e, i, v, x[i], W - 1) for i, v in enumerate(values)))


def node(P, z, j, x):
    """Node j of level z of the tree, from its two children x."""
    return th(P, adrs(TREE, 0, z, j), x)


def climb(P, value, e, path):
    """The root from a leaf and its siblings."""
    for z, sibling in enumerate(path, 1):
        value = node(P, z, e >> z, value + sibling if (e >> (z - 1)) & 1 == 0 else sibling + value)
    return value


# Key generation, signing, verification

def merkle(P, first, leaves, height, other=None):
    """The levels 0 to height above `leaves`, the leaves from index `first` on. A node whose subtree holds none
    of them is `other(z, j)` (a pruned key's surrogate); the specification's tree has none."""
    levels = [leaves]
    for z in range(1, height + 1):
        low, base = levels[-1], first >> (z - 1)
        last = (first + len(leaves) - 1) >> z

        def child(j):
            return low[j - base] if 0 <= j - base < len(low) else other(z - 1, j)
        levels.append([node(P, z, j, child(2 * j) + child(2 * j + 1)) for j in range(first >> z, last + 1)])
    return levels


def keygen_range(S, first, last):
    """A key over the leaf indices first..last: the subtrees outside are surrogates, read from SHAKE256 of the seed,
    and P binds the range. Over every leaf index it is the specification's key, which hashes 2^32 one-time keys."""
    assert len(S) == 32 and 0 <= first <= last < 2**H
    P, prf = keys(S, first, last)

    def surrogate(z, j):
        return secrets(P, S, 1, adrs(SURROGATE, 0, z, j))[0]
    levels = merkle(P, first, [wots_pk(P, S, e) for e in range(first, last + 1)], H, surrogate)
    root = levels[H][0]
    return P + root, (S, P, prf, root, first, last, levels, surrogate)


def sign(sk, e, m):
    """The signature of m at leaf index e: e (4 bytes, big-endian), the least randomizer from R0 on, big-endian
    modulo 2^(8 N), whose digest has digits of sum T, the chains opened at its digits, the path. Never sign two
    messages at one leaf index."""
    S, P, prf, root, first, last, levels, surrogate = sk
    assert len(m) == MSG_LEN and first <= e <= last
    R0 = int.from_bytes(keccak256(prf + P + FRAME + m + be32(e))[:N], "big")
    for c in range(ATTEMPTS):
        R = ((R0 + c) % 2**(8 * N)).to_bytes(N, "big")
        x = digits(P, root, e, m, R)
        if sum(x) == T:
            break
    else:
        return None
    starts = wots_secrets(P, S, e)
    values = [chain(P, e, i, starts[i], 0, x[i]) for i in range(V)]
    path = [levels[z][(e >> z ^ 1) - (first >> z)] if 0 <= (e >> z ^ 1) - (first >> z) < len(levels[z])
            else surrogate(z, e >> z ^ 1) for z in range(H)]
    return e.to_bytes(4, "big") + R + b"".join(values) + b"".join(path)


def verify(pk, m, sig):
    if len(pk) != 2 * N or len(m) != MSG_LEN or len(sig) != SIG:
        return False
    P, root = pk[:N], pk[N:]
    e, R = int.from_bytes(sig[:4], "big"), sig[4:4 + N]
    leaf = wots_pk_from_sig(P, root, e, m, R, chunks(sig[4 + N:4 + N + V * N], N))
    return leaf is not None and climb(P, leaf, e, chunks(sig[4 + N + V * N:], N)) == root


if __name__ == "__main__":
    assert keccak256(b"").hex() == "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"
    assert shake256(b"", 4).hex() == "46b9dd2b"
    pk, sk = keygen_range(bytes(32), 1024, 2047)
    m = bytes(range(MSG_LEN))
    sig = sign(sk, 1500, m)
    assert len(sig) == SIG == 2264 and verify(pk, m, sig) and sig[:4] == (1500).to_bytes(4, "big")
    assert not verify(pk, m, (1501).to_bytes(4, "big") + sig[4:])
    assert not verify(pk, m[::-1], sig) and not verify(pk, m, sig[:-1] + bytes([sig[-1] ^ 1]))
    print("ok: public key", pk.hex())
