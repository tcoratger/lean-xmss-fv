#!/usr/bin/env python3
"""The cost model of leanXMSS: the size of a signature and what key generation, signing and verification cost,
for the parameters of formal/Scheme/Spec.lean.

    python3 scripts/scheme.py            prints them

The unit of every cost is the Keccak-f permutation: a call of l bytes to Keccak-256 costs floor(l / 136) + 1 of
them, and a call to SHAKE256 absorbs the same way and then one more permutation for each block of 136 output bytes
after the first. Every tweakable hash is P || ADRS || payload (20 + 22 bytes before its payload), truncated to 20
bytes; the secrets are read from SHAKE256(P || ADRS || S), the seed S last.

The scheme is stateful: a key signs once at each of its 2^H leaf indices. Key generation hashes all 2^H one-time
keys; a signature grinds its randomizer until the digits of the digest sum to the target (CODEWORD is the chance of
one attempt, exact), opens the chains and rebuilds the 2^CACHED one-time keys under the signed leaf for the lower
levels of its path (the key keeps the levels from CACHED up).
"""

import json
import math
import os
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))

# ---------------------------------------------------------------- the parameters, which formal/Scheme/Spec.lean defines

N = 20            # bytes of a hash value, of the public parameter P and of the randomizer R
BITS = 159        # the security level that formal/Statements/ states
ADRS = 22         # bytes of FIPS 205's compressed address (ADRSc)
H = 32            # the height of the tree: 2^H one-time keys, one per leaf index
CACHED = 10       # the key keeps the levels of the tree from CACHED up; a signature rebuilds those below
CHAINS, CHAIN_LENGTH, TARGET_SUM = 80, 4, 160   # WOTS+C: V chains of W positions (2-bit digits), digits of sum T
MESSAGE = 40      # bytes of a message
ATTEMPTS = 2**H   # the signer's search for a randomizer stops after this many
SEED, TAG = 32, 8  # bytes of the key's seed S and of the tag hashed before it ("leanXMSS")
FRAME = 2 + 18    # 0x00, the length of the context, the context: FIPS 205's framing of the message
def _check(cond, msg="scheme invariant failed"):
    if not cond:
        raise RuntimeError(msg)


# the digits are the first 160 bits of the digest, all of its N bytes
_check(CHAINS * (CHAIN_LENGTH.bit_length() - 1) == 8 * N)

SIZE = N + CHAINS * N + H * N       # bytes of a signature: randomizer, chain values, path
PUBLIC_KEY = 2 * N                  # root || P
RATE = 136                          # bytes Keccak-256 and SHAKE256 absorb per Keccak-f permutation

# ---------------------------------------------------------------- hash calls


def cost(length):
    """Keccak-f permutations of a hash of `length` bytes."""
    return length // RATE + 1


def call(payload):
    """Keccak-f permutations of a tweakable hash: P || ADRS || payload."""
    return cost(N + ADRS + payload)


DERIVE = cost(N + ADRS + SEED)      # SHAKE256(P || ADRS || S) absorbs 74 bytes in one permutation
_check(DERIVE == 1)


def derive(count):
    """Permutations of one SHAKE256 call that gives `count` secrets of N bytes."""
    return DERIVE + -(-count * N // RATE) - 1


def n_sum(v, q, s):
    """Number of v-tuples in [0, q - 1] with sum s."""
    poly = [1]
    for _ in range(v):
        new = [0] * (len(poly) + q - 1)
        for i, c in enumerate(poly):
            for d in range(q):
                new[i + d] += c
        poly = new
    return poly[s] if 0 <= s < len(poly) else 0


KEYS = cost(TAG + 4 + 4 + 4 + ADRS + SEED)  # P and SK.prf: SHAKE256(tag || 0^4 || first || last || ADRS || S), 74 bytes read to 52
SECRETS = derive(CHAINS)                   # the chain starts of a one-time key: one SHAKE256 call, 1,600 bytes
STEP = call(N)                             # a chain step
LEAF = call(CHAINS * N)                    # a one-time public key, from its chain ends
NODE = call(2 * N)                         # a node, from its two children
RANDOMIZER = cost(32 + N + FRAME + MESSAGE + 4)    # R0: Keccak-256(SK.prf || P || FRAME || M || e), 116 bytes
DIGEST = cost(3 * N + FRAME + MESSAGE + 4)         # the digest: Keccak-256(R || P || root || FRAME || M || e), 124 bytes
_check((KEYS, SECRETS, STEP, LEAF, NODE, RANDOMIZER, DIGEST) == (1, 12, 1, 13, 1, 1, 1))

WOTS_KEY = SECRETS + CHAINS * (CHAIN_LENGTH - 1) * STEP + LEAF   # one leaf: 265 permutations
WOTS_KEY_CALLS = 1 + CHAINS * (CHAIN_LENGTH - 1) + 1
VERIFY_STEPS = CHAINS * (CHAIN_LENGTH - 1) - TARGET_SUM   # the chain steps left to the verifier: 80

CODEWORD = Fraction(n_sum(CHAINS, CHAIN_LENGTH, TARGET_SUM), CHAIN_LENGTH**CHAINS)   # an attempt's digits sum to T
TRIES = 1 / CODEWORD   # the expected attempts of a search that never stops, ~2^16.36
# The expected attempts of the signer's search, which stops after ATTEMPTS: sum over k < ATTEMPTS of (1 - p)^k,
# TRIES less TRIES (1 - p)^ATTEMPTS, a term below 2^-40000: TRIES to every printed digit.
_check(ATTEMPTS * -math.log2(1 - float(CODEWORD)) > 40000)


def keygen():
    """Permutations of key generation: P and SK.prf, the 2^H one-time keys, the 2^H - 1 nodes above them."""
    return KEYS + 2**H * WOTS_KEY + (2**H - 1) * NODE


def keygen_calls():
    """Hash calls of key generation."""
    return 1 + 2**H * WOTS_KEY_CALLS + 2**H - 1


# What a signature costs besides its search: R0, the chains opened at the digits (the starts and T steps), the
# 2^CACHED one-time keys under the signed leaf and the nodes up to the cached level.
SIGN_FIXED = RANDOMIZER + SECRETS + TARGET_SUM * STEP + 2**CACHED * WOTS_KEY + (2**CACHED - 1) * NODE


def sign_worst():
    """Permutations of a signature whose search runs to its limit: ATTEMPTS digests."""
    return SIGN_FIXED + ATTEMPTS * DIGEST


def sign_expected():
    """Expected permutations of a signature: TRIES digests (see TRIES)."""
    return SIGN_FIXED + TRIES * DIGEST


def search_within(bits):
    """The fewest attempts k with exp(-p k) <= 2^-bits, so (1 - p)^k <= 2^-bits: the search takes more than k attempts
    with probability at most 2^-bits. formal/Statements/Costs.lean proves this k (it bounds (1 - p)^k by
    exp(-p k)); the least k with (1 - p)^k <= 2^-160 is 55 smaller. Floating point: k is far from a boundary."""
    return math.ceil(bits * math.log(2) / float(CODEWORD))


def sign_within(bits):
    """Permutations a signature exceeds with probability at most 2^-bits."""
    return SIGN_FIXED + search_within(bits) * DIGEST


VERIFY = DIGEST + VERIFY_STEPS * STEP + LEAF + H * NODE        # 126 permutations, those of an accepting verification
VERIFY_CALLS = 1 + VERIFY_STEPS + 1 + H                        # 114 hash calls
_check((keygen(), SIGN_FIXED, VERIFY) == (266 * 2**32, 272_556, 126))

# ---------------------------------------------------------------- the EVM

# verify(bytes20 root, bytes20 P, uint32 e, bytes32 m0, bytes8 m1, bytes sig): selector, root, P, leaf index,
# the message as two words, offset, length; then the signature, padded to 32 bytes
CALLDATA_HEAD = 4 + 32 + 32 + 32 + 32 + 32 + 32 + 32
CALLDATA = CALLDATA_HEAD + -(-SIZE // 32) * 32


def gas_report():
    return json.load(open(os.path.join(HERE, "..", "evm", "gas.json")))


def execution_gas():
    """The most callee gas + warm STATICCALL access (100) one verification consumes for any input (add 2,500 for a
    cold call; excludes caller-side ABI setup, caller memory expansion, codehash checks, and EIP-150 63/64 forwarding
    headroom): the bound `evm/gen.py --measure` computes from the exact linear gas model in evm/gas.json."""
    return gas_report()["execution_gas"]


def runtime_bytes():
    """Size in bytes of the deployed standalone verifier runtime (`evm/bytecode/leanxmss.hex`)."""
    return gas_report()["runtime_bytes"]


# ---------------------------------------------------------------- output


def main():
    print(f"leanXMSS: {BITS} bits, hash values of {N} bytes; tree of height {H} (2^{H} signatures), WOTS+C {CHAINS} "
          f"chains of length {CHAIN_LENGTH}, T = {TARGET_SUM} (codeword probability 2^{math.log2(CODEWORD):.3f}, "
          f"{float(TRIES):,.2f} attempts expected)")
    print(f"public key {PUBLIC_KEY} bytes, signature {SIZE:,} bytes; verification {VERIFY} Keccak-f permutations "
          f"in {VERIFY_CALLS} hash calls")
    print(f"key generation {keygen():,} permutations (266 * 2^32) in {keygen_calls():,} hash calls")
    print(f"signing: {float(sign_expected()):,.0f} expected ({SIGN_FIXED:,} besides the search), at most "
          f"{sign_worst():,} (2^32 + {sign_worst() - 2**32:,}), more than {sign_within(160):,} with probability at most "
          f"2^-160")
    print(f"EVM: runtime {runtime_bytes():,} bytes, calldata {CALLDATA:,} bytes, execution at most "
          f"{execution_gas():,} gas for any input (warm call; add 2,500 for a cold one)")


if __name__ == "__main__":
    main()
