#!/usr/bin/env python3
"""The EVM verifier of leanXMSS, its geas assembly, bytecodes, Solidity package, tests and measured gas.

    python3 evm/gen.py                 writes asm/, bytecode/, src/ and test/ (needs pycryptodome and geas v0.3.3)
    python3 evm/gen.py --measure       runs `forge test` and writes gas.json

The scheme is xmss.py's: hash values, the public parameter P and the randomizer R of 20 bytes; every tweakable hash
is Keccak-256(P || ADRSc || payload) truncated to 20 bytes, ADRSc FIPS 205's 22-byte compressed address; one tree of
height 32 over WOTS+C one-time keys of 80 chains of length 4 whose digits sum to 160; messages of 40 bytes, signatures
of 2,264 bytes. Every key and signature here is made and checked by xmss.py, run with pycryptodome's Keccak-256 and
hashlib's SHAKE256 in place of its pure-Python sponge. The keys are pruned (xmss.keygen_range: the reference
signer's key over a range of leaf indices, the subtrees outside replaced by surrogate nodes): a verifier does not
depend on the range, and the specification's key, over every leaf index, hashes 2^32 one-time keys.

asm/main.eas is the canonical standalone verifier in geas (`#pragma target "prague"`), assembled with pinned geas
v0.3.3 into bytecode/leanxmss.hex; asm/ctor.eas wraps it in a 10-byte Prague constructor (bytecode/leanxmss_initcode.hex).
It implements the standard Solidity ABI `verify(bytes20 P, bytes20 root, bytes32 m0, bytes8 m1, bytes sig)`
returning `bool`, using geas's `.selector(...)` builtin so both system contracts (via STATICCALL) and Solidity callers
(via src/ILeanXmss.sol, src/LeanXmss.sol and src/LeanXmssDeployer.sol) call the same deployed verifier bytecode.

The public key P || root is two words, each value at the start of its word, whose 12 low bytes must be zero; the
message is two words, m0 its bytes 0 to 31 and m1 its bytes 32 to 39 at the start of its word, whose 24 low bytes must
be zero: a key and a message have one encoding. The leaf index e is the first 4 bytes of the signature, big-endian
(every 4-byte value is a leaf index of the tree of height 32). The signature must be where the ABI encoder puts it,
the offset word 0xa0 (it starts at byte 0xc4 of the calldata). A bad signature, one of another length included, gives
false; bad calldata (non-zero callvalue, wrong selector, low bytes of the key or of m1 that are not zero, another
offset, truncated or overflowing declared signature bytes) reverts. Both standard ABI-padded calldata (2,468 B) and
exact unpadded signature bytes (2,460 B) are accepted.

    calldata: selector (4) | P (32) | root (32) | m0 (32) | m1 (32) | 0xa0 (32) | 2,264 (32) | signature (2,264 [+ 8 pad])
    signature: leaf index e (4, big-endian) | R (20) | 80 chain values (20 each) | 32 siblings (20 each, bottom first)

The gas of the verifier is that of a warm STATICCALL to it from a contract (callee runtime gas + 100; a cold account
adds 2,500). A call whose digits sum to the target costs a base plus a cost for the digit of each chain (`gas_model`),
whether it is accepted or rejected at the root: `--measure` runs the verifier on GAS_SAMPLE signatures, fits those
costs exactly (integers, no residual on any call) and takes their largest sum over every V digits of sum T
(`gas_bound`), the bound gas.json gives. Any other call stops earlier: at once for bad calldata or another length,
and after the digest, before any chain, for another sum; so the bound holds for every input. `--measure` asserts
that no call it runs exceeds it: the vectors, the sample, and rejected calls (`rejected_calls`).
"""

from fractions import Fraction
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

from Crypto.Hash import keccak

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, "..", "scripts")]
import scheme
import xmss

GEAS_VERSION = "v0.3.3"
EVM_VERSION = "prague"

calls = 0       # the Keccak-256 calls xmss.py has made


def check(cond, msg="invariant failed"):
    if not cond:
        raise RuntimeError(msg)


def K(data):
    return keccak.new(digest_bits=256, data=data).digest()


def counted(data):
    global calls
    calls += 1
    return K(data)


# xmss.py's sponges, fast: its functions look the names up at every call
xmss.keccak256 = counted
xmss.shake256 = lambda data, length: hashlib.shake_256(data).digest(length)

N, V, W, T, H, SIG = xmss.N, xmss.V, xmss.W, xmss.T, xmss.H, xmss.SIG
check((N, V, W, T, H, xmss.MSG_LEN, SIG) == (scheme.N, scheme.CHAINS, scheme.CHAIN_LENGTH, scheme.TARGET_SUM,
                                             scheme.H, scheme.MESSAGE, scheme.SIZE),
      "xmss.py and scripts/scheme.py parameters differ")
DB = W.bit_length() - 1             # bits of a digit
PER = 8 // DB                       # digits per byte
check(W == 1 << DB and V * DB == 8 * N and 32 < xmss.MSG_LEN <= 64, "unsupported WOTS/message geometry")
TAIL = xmss.MSG_LEN - 32            # 8: the bytes of the message in m1

ABI_SIGNATURE = f"verify(bytes{N},bytes{N},bytes32,bytes{TAIL},bytes)"
ABI_FULL = f"{ABI_SIGNATURE}(bool)"
SIG_AT = scheme.CALLDATA_HEAD       # 0xc4: the signature in the calldata, where the ABI encoder puts it
SELECTOR = K(ABI_SIGNATURE.encode())[:4]


# ---------------------------------------------------------------- geas toolchain

def _resolve_exec(path):
    """Resolves an executable path (bare command or relative path) to an absolute path, or None."""
    if not path:
        return None
    resolved = shutil.which(path) if os.sep not in path else os.path.abspath(path)
    if resolved and os.path.isfile(resolved) and os.access(resolved, os.X_OK):
        return os.path.abspath(resolved)
    return None


def _geas_version(path):
    """Returns the geas version string (e.g. 'v0.3.3') reported by `geas -h`, or None."""
    try:
        run = subprocess.run([path, "-h"], capture_output=True, text=True)
    except OSError:
        return None
    m = re.search(r"^Version:\s*(\S+)", run.stdout + "\n" + run.stderr, re.M)
    return m.group(1) if m else None


def find_geas():
    """Finds the pinned geas binary (`GEAS_VERSION`) as an absolute path. Checks $GEAS strictly if set."""
    env = os.environ.get("GEAS")
    if env:
        resolved = _resolve_exec(env)
        ver = _geas_version(resolved) if resolved else None
        if ver != GEAS_VERSION:
            raise RuntimeError(f"GEAS={env!r} resolved to {resolved!r} with version {ver!r}, expected {GEAS_VERSION}")
        return resolved

    candidates = [
        shutil.which("geas"),
        os.path.join(HERE, "bin", f"geas-{GEAS_VERSION.lstrip('v')}"),
        os.path.expanduser("~/go/bin/geas"),
    ]
    seen = []
    for raw in candidates:
        path = _resolve_exec(raw)
        if path:
            ver = _geas_version(path)
            if ver == GEAS_VERSION:
                return path
            seen.append((path, ver))
    raise RuntimeError(
        f"geas {GEAS_VERSION} not found (checked PATH, evm/bin, ~/go/bin; saw {seen}). "
        f"Install with: go install github.com/fjl/geas/cmd/geas@{GEAS_VERSION}"
    )


def format_and_assemble_geas(main_eas, ctor_eas):
    """Formats and assembles main.eas and ctor.eas with pinned geas, enforcing zero stackcheck warnings."""
    geas = find_geas()
    with tempfile.TemporaryDirectory() as tmp:
        files = {"main.eas": main_eas, "ctor.eas": ctor_eas}
        formatted = {}
        for name, src in files.items():
            path = os.path.join(tmp, name)
            open(path, "w").write(src)
            fmt = subprocess.run([geas, "-f", name], cwd=tmp, capture_output=True, text=True)
            if fmt.returncode != 0 or fmt.stderr.strip():
                raise RuntimeError(f"geas -f failed on {name}:\n{fmt.stderr}{fmt.stdout}")
            formatted[name] = fmt.stdout
            open(path, "w").write(fmt.stdout)
            chk = subprocess.run([geas, "-f", "-check", name], cwd=tmp, capture_output=True, text=True)
            if chk.returncode != 0:
                raise RuntimeError(f"geas -f -check failed on {name}:\n{chk.stderr}{chk.stdout}")

        out = {}
        for key, name in (("main", "main.eas"), ("ctor", "ctor.eas")):
            run = subprocess.run([geas, "-a", "-no-nl", name], cwd=tmp, capture_output=True, text=True)
            if run.returncode != 0 or run.stderr.strip():
                raise RuntimeError(f"geas assembly error/warning on {name}:\n{run.stderr}{run.stdout}")
            hex_str = run.stdout.strip()
            check(bool(hex_str) and len(hex_str) % 2 == 0, f"bad hex output from {name}")
            out[key] = bytes.fromhex(hex_str)

    runtime, initcode = out["main"], out["ctor"]
    check(initcode.endswith(runtime) and len(initcode) - len(runtime) == 10,
          f"unexpected initcode/runtime sizes: {len(initcode)} vs {len(runtime)}")
    verify_pure_opcodes(runtime)
    return formatted["main.eas"], formatted["ctor.eas"], runtime, initcode


# Stateless pure opcode allowlist for the assembled runtime bytecode.
ALLOWED_OPCODES = (
    {0x01, 0x02, 0x10, 0x11, 0x14, 0x15, 0x16, 0x17, 0x18, 0x1a, 0x1b, 0x1c, 0x20,
     0x34, 0x35, 0x36, 0x37, 0x50, 0x52, 0x53, 0x56, 0x57, 0x5b, 0x5f, 0xf3, 0xfd}
    | set(range(0x60, 0x80))    # PUSH1..PUSH32
    | set(range(0x80, 0x90))    # DUP1..DUP16
    | set(range(0x90, 0xa0))    # SWAP1..SWAP16
)


def verify_pure_opcodes(bytecode):
    """Disassembles `bytecode` linearly and verifies every opcode is in ALLOWED_OPCODES (stateless, no EXP)."""
    pc = 0
    n = len(bytecode)
    while pc < n:
        op = bytecode[pc]
        check(op in ALLOWED_OPCODES, f"disallowed opcode {op:#04x} at pc {pc:#x}")
        if 0x60 <= op <= 0x7f:
            width = op - 0x5f
            check(pc + 1 + width <= n, f"truncated PUSH at pc {pc:#x}")
            pc += 1 + width
        else:
            pc += 1


# ---------------------------------------------------------------- digit sum

def digit(d, i):
    """Digit i of the word d, as xmss.digits reads the digest: two bits, the most significant digit of a byte first."""
    return (d >> (256 - DB * (i + 1))) & (W - 1)


def ones(lane, count, at=0):
    """`count` ones, one at the bottom of each lane of `lane` bits, from bit `at` up."""
    return sum(1 << (at + lane * i) for i in range(count))


def digit_sum():
    """The sum of the V digits of DB bits, the first N bytes of the word `d`, in lanes: constants, Yul statements
    for the test oracle, and the same computation in Python over 256-bit words.

    No lane carries, for any word. `d` is shifted right by 256 - 8 N bits so the N bytes sit in the low N bytes.
    A first fold adds the two digits of each 4-bit nibble (at most 6 < 2^4); a second adds the two nibbles of each
    byte (at most 12 < 2^8). Multiplying by sum_{j=0}^{N-1} 2^(8 j) puts the sum of all N bytes (at most 12 N = 240
    < 2^8) in byte 32 - N of the 32-byte word."""
    check(DB == 2 and N * 4 * (W - 1) < 256, "lane digit sum requires 2-bit digits and sum < 256")
    shift = 256 - 8 * N
    m2 = ones(8, N) * 0x33
    m4 = ones(8, N) * 0x0f
    one = ones(8, N)
    sum_byte = 32 - N
    fold = [
        f"let x := shr({shift}, d)",
        f"x := add(and(x, {m2:#x}), and(shr(2, x), {m2:#x}))",
        f"x := and(add(x, shr(4, x)), {m4:#x})",
    ]
    total = f"byte({sum_byte}, mul(x, {one:#x}))"

    def py(d):
        word = (1 << 256) - 1
        x = d >> shift
        x = ((x & m2) + ((x >> 2) & m2)) & word
        x = (x + (x >> 4)) & m4
        return (((x * one) & word) >> (248 - 8 * sum_byte)) & 0xff

    return (shift, m2, m4, one, sum_byte), fold, total, py


def plain_sum(d):
    """The sum of the V digits of `d`, one by one, as xmss.digits reads them."""
    return sum(digit(d, i) for i in range(V))


def digit_patterns():
    """Words to check the sum of the digits on: for each byte of the code, its 256 values, the other digits all 0,
    all 3, alternately 3 and 0, or those of a hash, the bits past the code all 0 or all 1; and words of hashes."""
    tail = (1 << (256 - 8 * N)) - 1
    code = ~tail & ((1 << 256) - 1)
    bases = [0, code, ones(4, 64) * 3 & code] + [int.from_bytes(K(bytes([i])), "big") for i in range(2)]
    for base in bases:
        for word in (base & code, (base & code) | tail):
            for at in range(248, 248 - 8 * N, -8):          # the byte at bit `at`
                for x in range(256):
                    yield (word & ~(255 << at)) | (x << at)
    for i in range(4096):
        yield int.from_bytes(K(b"digits" + i.to_bytes(4, "big")), "big")


# ---------------------------------------------------------------- geas sources

def main_eas_source():
    """The standalone geas verifier (`asm/main.eas`) for the current scheme parameters."""
    check((N, V, W, T, H, TAIL, SIG) == (20, 80, 4, 160, 32, 8, 2264), "unexpected scheme parameters")
    check(SIG_AT == 0xc4 and len(xmss.FRAME) == 20 and xmss.FRAME[0] == 0, "unexpected calldata/frame layout")

    (shift, m2, m4, one, sum_byte), _, _, py = digit_sum()
    check(all(py(x) == plain_sum(x) for x in digit_patterns()), "lane digit sum disagrees with plain sum")

    # Verify aligned-split ADRSc packing for N = 20 (P || ADRSc = 42 bytes):
    #   word 0 (+0x00, 32B): P (20) || 0^9 (9) || typ (1) || BE_16(e >> 16) (2)
    #   word 1 (+0x20, 10B): BE_16(e & 0xffff) (2) || BE_32(word2) (4) || BE_32(word3) (4)
    # Payload starts at +0x2a; chain step is 0x3e (62B), leaf is 0x66a (1642B), tree node is 0x52 (82B).
    mem_x, mem_y, mem_z, mem_leaf = 0x00, 0x50, 0xa0, 0xf0
    adrs_payload = N + 22                                   # 0x2a
    step_len = adrs_payload + N                             # 0x3e
    pair_len = adrs_payload + 2 * N                         # 0x52
    leaf_len = adrs_payload + V * N                         # 0x66a
    node_left = mem_x + adrs_payload                        # 0x2a
    node_right = node_left + N                              # 0x3e
    check((node_left ^ N) == node_right and (node_right ^ N) == node_left, "node child XOR invariant failed")
    check(mem_x + adrs_payload + 32 <= mem_y and mem_y + adrs_payload + 32 <= mem_z
          and mem_z + adrs_payload + 32 <= mem_leaf, "chain scratch buffers overlap")

    for e in (0, 1, 677, 0x12345678, 0x9abcdef0, 2**32 - 1):
        for typ in (xmss.CHAIN, xmss.WOTS_PK):
            w0 = (typ << 16) | (e >> 16)
            w1 = (e & 0xffff) << 240
            check(w0.to_bytes(12, "big") + w1.to_bytes(32, "big")[:10] == xmss.adrs(typ, e), "adrs packing mismatch")
        for pos in range(W - 1):
            w0 = e >> 16
            w1 = ((e & 0xffff) << 240) | (pos << 176)
            buf = bytearray(w0.to_bytes(12, "big") + w1.to_bytes(32, "big")[:10])
            buf[17] = 79  # chain index written via mstore8 at +0x25 (12 + 5 = 17)
            check(bytes(buf) == xmss.adrs(xmss.CHAIN, e, 79, pos), "chain adrs packing mismatch")
        parent = e >> 1
        for z in (1, 16, H):
            w0 = xmss.TREE << 16
            w1 = (z << 208) | (parent << 176)
            check(w0.to_bytes(12, "big") + w1.to_bytes(32, "big")[:10] == xmss.adrs(xmss.TREE, 0, z, parent),
                  "tree adrs packing mismatch")

    frame_int = int.from_bytes(xmss.FRAME, "big")           # leading 0x00 byte dropped; << 96 left-aligns 20B
    check(((frame_int << shift) & ((1 << 256) - 1)).to_bytes(32, "big")[:len(xmss.FRAME)] == xmss.FRAME,
          "frame shift mismatch")
    ctx_label = xmss.CONTEXT.rstrip(b"\x00").decode()
    ctx_pad = len(xmss.CONTEXT) - len(ctx_label)
    ctx_desc = f'"{ctx_label}"' + (f" || 0^{ctx_pad}" if ctx_pad else "")

    sig_r = SIG_AT + 4                                      # 0xc8: after the 4-byte leaf index
    sig_values = sig_r + N                                  # 0xdc
    sig_siblings = sig_values + V * N                       # 0x71c
    check(sig_siblings + H * N == SIG_AT + SIG, "signature offsets mismatch")

    return f""";;; leanXMSS standalone EVM verifier (generated by evm/gen.py).
;;;
;;; Scheme: {scheme.BITS} bits (hash values of {N} bytes), one Merkle tree of height {H},
;;; WOTS+C {V} chains of length {W} with target digit sum {T}, {xmss.MSG_LEN}-byte messages,
;;; {SIG}-byte signatures.
;;;
;;; ABI:
;;;   {ABI_FULL}
;;;
;;; Calldata layout:
;;;   0x00..0x04  selector    .selector("{ABI_SIGNATURE}")
;;;   0x04..0x24  P           {N} bytes left-aligned (low {32 - N} bytes must be zero)
;;;   0x24..0x44  root        {N} bytes left-aligned (low {32 - N} bytes must be zero)
;;;   0x44..0x64  m0          message bytes 0..31
;;;   0x64..0x84  m1          message bytes 32..{xmss.MSG_LEN - 1} left-aligned (low {32 - TAIL} bytes must be zero)
;;;   0x84..0xa4  sig offset  must be 0xa0 (signature bytes start at 0xc4)
;;;   0xa4..0xc4  sig length  must not overflow or exceed calldatasize; != {SIG} returns false
;;;   0xc4..      sig         e (4, big-endian) || R ({N}) || {V} chain values ({V * N}) || {H} siblings ({H * N})
;;;
;;; Invalid signatures (wrong length, off-sum codeword, or root mismatch) return
;;; ABI `false` (32 zero bytes). Malformed calldata or non-zero callvalue reverts.
;;; Both standard ABI-padded calls ({scheme.CALLDATA} B) and exact unpadded signature calls
;;; ({SIG_AT + SIG} B) are accepted.
;;;
;;; Memory layout (no zero-memory assumption; uses [0x00, 0x766)):
;;;   mem_x    = {mem_x:#04x}  digest ({3 * N + len(xmss.FRAME) + xmss.MSG_LEN + 4:#x} B), chain step leaving pos 2 ({step_len:#x} B), path nodes ({pair_len:#x} B)
;;;   mem_y    = {mem_y:#04x}  chain step leaving pos 1 ({step_len:#x} B)
;;;   mem_z    = {mem_z:#04x}  chain step leaving pos 0 ({step_len:#x} B)
;;;   mem_leaf = {mem_leaf:#04x}  one-time key input ({leaf_len:#x} B; chain ends at {mem_leaf + adrs_payload:#05x})

#pragma target "{EVM_VERSION}"

#define sel_verify = .selector("{ABI_SIGNATURE}")

#define sig_at = {SIG_AT:#x}
#define sig_r = {sig_r:#x}
#define sig_bytes = {SIG}
#define sig_values = {sig_values:#x}
#define sig_siblings = {sig_siblings:#x}

#define mem_x = {mem_x:#04x}
#define mem_y = {mem_y:#04x}
#define mem_z = {mem_z:#04x}
#define mem_leaf = {mem_leaf:#04x}
#define mem_ends = mem_leaf + {adrs_payload:#x}

#define leaf_size = {leaf_len:#x}
#define chain_count = {V}
#define target_sum = {T}

;;; Word 0 of every tweakable hash input is P (20B) || 0^9 || typ (1B) || BE_16(e >> 16).
#define leaf_type = {xmss.WOTS_PK} << 16
#define tree_type = {xmss.TREE} << 16

;;; 20-byte domain frame: 0x00 || 0x12 || {ctx_desc} (shifted left by {shift} bits).
#define frame = {frame_int:#x}

;;; Codeword lane-summation masks over the top {N} bytes.
#define mask_2bit = {m2:#x}
#define mask_4bit = {m4:#x}
#define byte_ones = {one:#x}

;;; The two {N}-byte child slots of a Merkle node in mem_x ({node_left:#x} ^ {N:#x} == {node_right:#x}).
#define node_left = mem_x + {adrs_payload:#x}
#define node_right = mem_x + {adrs_payload + N:#x}

;;; ----------------------------------------------------------------------------
;;; ABI DISPATCH AND VALIDATION ------------------------------------------------
;;; ----------------------------------------------------------------------------

    ;; Reject non-zero callvalue.
    callvalue                ; [value]
    jumpi @revert            ; []

    ;; Require at least the {SIG_AT}-byte ABI head.
    calldatasize             ; [cds]
    push sig_at              ; [sig_at, cds]
    gt                       ; [sig_at > cds]
    jumpi @revert            ; []

    ;; Match 4-byte function selector.
    push 0                   ; [0]
    calldataload             ; [w0]
    push 224                 ; [224, w0]
    shr                      ; [sel]
    push sel_verify          ; [sel_verify, sel]
    xor                      ; [diff]
    jumpi @revert            ; []

    ;; Load root, P, m1 and check canonical zero padding + offset 0xa0 in one branch.
    push 0x24                ; [0x24]
    calldataload             ; [root]
    dup1                     ; [root, root]
    push {8 * N}             ; [160, root, root]
    shl                      ; [pad, root]

    push 0x04                ; [0x04, pad, root]
    calldataload             ; [P, pad, root]
    dup1                     ; [P, P, pad, root]
    push {8 * N}             ; [160, P, P, pad, root]
    shl                      ; [p_pad, P, pad, root]
    swap1                    ; [P, p_pad, pad, root]
    swap2                    ; [pad, p_pad, P, root]
    or                       ; [pad, P, root]

    push 0x64                ; [0x64, pad, P, root]
    calldataload             ; [m1, pad, P, root]
    dup1                     ; [m1, m1, pad, P, root]
    push {8 * TAIL}          ; [64, m1, m1, pad, P, root]
    shl                      ; [m1_pad, m1, pad, P, root]
    swap1                    ; [m1, m1_pad, pad, P, root]
    swap2                    ; [pad, m1_pad, m1, P, root]
    or                       ; [pad, m1, P, root]

    push 0x84                ; [0x84, pad, m1, P, root]
    calldataload             ; [off, pad, m1, P, root]
    push {SIG_AT - 36:#x}    ; [0xa0, off, pad, m1, P, root]
    xor                      ; [off_err, pad, m1, P, root]
    or                       ; [err, m1, P, root]
    jumpi @revert            ; [m1, P, root]

    ;; Validate signature length: overflow or truncated calldata reverts; other lengths return false.
    push 0xa4                ; [0xa4, m1, P, root]
    calldataload             ; [sig_len, m1, P, root]
    dup1                     ; [sig_len, sig_len, m1, P, root]
    push 64                  ; [64, sig_len, sig_len, m1, P, root]
    shr                      ; [sig_len>>64, sig_len, m1, P, root]
    jumpi @revert            ; [sig_len, m1, P, root]

    dup1                     ; [sig_len, sig_len, m1, P, root]
    push sig_at              ; [sig_at, sig_len, sig_len, m1, P, root]
    add                      ; [end, sig_len, m1, P, root]
    calldatasize             ; [cds, end, sig_len, m1, P, root]
    lt                       ; [cds < end, sig_len, m1, P, root]
    jumpi @revert            ; [sig_len, m1, P, root]

    push sig_bytes           ; [sig_bytes, sig_len, m1, P, root]
    xor                      ; [len_diff, m1, P, root]
    jumpi @ret_false         ; [m1, P, root]

    ;; The leaf index: the first 4 signature bytes, big-endian.
    push sig_at              ; [sig_at, m1, P, root]
    calldataload             ; [w, m1, P, root]
    push 224                 ; [224, w, m1, P, root]
    shr                      ; [e, m1, P, root]
    swap1                    ; [m1, e, P, root]

;;; ----------------------------------------------------------------------------
;;; MESSAGE DIGEST AND CODEWORD CHECK ------------------------------------------
;;; ----------------------------------------------------------------------------

    ;; Digest input at 0x00..0x7c:
    ;;   0x00..0x14  R (20)
    ;;   0x14..0x28  P (20)
    ;;   0x28..0x3c  root (20)
    ;;   0x3c..0x50  FRAME (20)
    ;;   0x50..0x70  m0 (32)
    ;;   0x70..0x78  m1[0:8] (8)
    ;;   0x78..0x7c  BE_32(e) (4)
    dup2                     ; [e, m1, e, P, root]
    push {256 - 8 * TAIL - 32} ; [160, e, m1, e, P, root]
    shl                      ; [e<<160, m1, e, P, root]
    or                       ; [m1_e, e, P, root]
    push 0x70                ; [0x70, m1_e, e, P, root]
    mstore                   ; [e, P, root]

    push sig_r               ; [sig_r, e, P, root]
    calldataload             ; [R, e, P, root]
    push 0                   ; [0, R, e, P, root]
    mstore                   ; [e, P, root]

    dup2                     ; [P, e, P, root]
    push {N:#x}              ; [0x14, P, e, P, root]
    mstore                   ; [e, P, root]

    swap2                    ; [root, P, e]
    push {2 * N:#x}          ; [0x28, root, P, e]
    mstore                   ; [P, e]

    push frame               ; [frame, P, e]
    push {shift}             ; [96, frame, P, e]
    shl                      ; [frame<<96, P, e]
    push {3 * N:#x}          ; [0x3c, frame<<96, P, e]
    mstore                   ; [P, e]

    push 0x44                ; [0x44, P, e]
    calldataload             ; [m0, P, e]
    push {3 * N + len(xmss.FRAME):#x} ; [0x50, m0, P, e]
    mstore                   ; [P, e]

    swap1                    ; [e, P]
    push {3 * N + len(xmss.FRAME) + xmss.MSG_LEN + 4:#x} ; [0x7c, e, P]
    push 0                   ; [0, 0x7c, e, P]
    keccak256                ; [digest, e, P]

    ;; Codeword check: sum of the {V} 2-bit digits of the top {N} bytes equals {T}.
    dup1                     ; [digest, digest, e, P]
    push {shift}             ; [96, digest, digest, e, P]
    shr                      ; [digits, digest, e, P]
    push mask_2bit           ; [m2, digits, digest, e, P]
    dup2                     ; [digits, m2, digits, digest, e, P]
    push 2                   ; [2, digits, m2, digits, digest, e, P]
    shr                      ; [digits>>2, m2, digits, digest, e, P]
    dup2                     ; [m2, digits>>2, m2, digits, digest, e, P]
    and                      ; [odd, m2, digits, digest, e, P]
    swap2                    ; [digits, m2, odd, digest, e, P]
    and                      ; [even, odd, digest, e, P]
    add                      ; [pairs, digest, e, P]
    dup1                     ; [pairs, pairs, digest, e, P]
    push 4                   ; [4, pairs, pairs, digest, e, P]
    shr                      ; [pairs>>4, pairs, digest, e, P]
    add                      ; [sums, digest, e, P]
    push mask_4bit           ; [m4, sums, digest, e, P]
    and                      ; [bytes, digest, e, P]
    push byte_ones           ; [ones, bytes, digest, e, P]
    mul                      ; [product, digest, e, P]
    push {sum_byte}          ; [12, product, digest, e, P]
    byte                     ; [sum, digest, e, P]
    push target_sum          ; [target_sum, sum, digest, e, P]
    xor                      ; [sum_diff, digest, e, P]
    jumpi @ret_false         ; [digest, e, P]

;;; ----------------------------------------------------------------------------
;;; WOTS+C CHAINS AND ONE-TIME PUBLIC KEY --------------------------------------
;;; ----------------------------------------------------------------------------

    ;; Initialize word 0 and word 1 of mem_x (pos 2), mem_y (pos 1), mem_z (pos 0),
    ;; and mem_leaf (typ = WOTS_PK). Writing mem_leaf + 0x20 also allocates past all
    ;; three chain buffers before the loop starts.
    dup2                     ; [e, digest, e, P]
    push 16                  ; [16, e, digest, e, P]
    shr                      ; [e_hi, digest, e, P]
    dup4                     ; [P, e_hi, digest, e, P]
    or                       ; [pe_hi, digest, e, P]

    dup3                     ; [e, pe_hi, digest, e, P]
    push 240                 ; [240, e, pe_hi, digest, e, P]
    shl                      ; [e_lo, pe_hi, digest, e, P]

    dup2                     ; [pe_hi, e_lo, pe_hi, digest, e, P]
    push mem_x               ; [mem_x, pe_hi, e_lo, pe_hi, digest, e, P]
    mstore                   ; [e_lo, pe_hi, digest, e, P]
    dup1                     ; [e_lo, e_lo, pe_hi, digest, e, P]
    push 2                   ; [2, e_lo, e_lo, pe_hi, digest, e, P]
    push 176                 ; [176, 2, e_lo, e_lo, pe_hi, digest, e, P]
    shl                      ; [2<<176, e_lo, e_lo, pe_hi, digest, e, P]
    or                       ; [w1_x, e_lo, pe_hi, digest, e, P]
    push mem_x + 0x20        ; [mem_x+0x20, w1_x, e_lo, pe_hi, digest, e, P]
    mstore                   ; [e_lo, pe_hi, digest, e, P]

    dup2                     ; [pe_hi, e_lo, pe_hi, digest, e, P]
    push mem_y               ; [mem_y, pe_hi, e_lo, pe_hi, digest, e, P]
    mstore                   ; [e_lo, pe_hi, digest, e, P]
    dup1                     ; [e_lo, e_lo, pe_hi, digest, e, P]
    push 1                   ; [1, e_lo, e_lo, pe_hi, digest, e, P]
    push 176                 ; [176, 1, e_lo, e_lo, pe_hi, digest, e, P]
    shl                      ; [1<<176, e_lo, e_lo, pe_hi, digest, e, P]
    or                       ; [w1_y, e_lo, pe_hi, digest, e, P]
    push mem_y + 0x20        ; [mem_y+0x20, w1_y, e_lo, pe_hi, digest, e, P]
    mstore                   ; [e_lo, pe_hi, digest, e, P]

    dup2                     ; [pe_hi, e_lo, pe_hi, digest, e, P]
    push mem_z               ; [mem_z, pe_hi, e_lo, pe_hi, digest, e, P]
    mstore                   ; [e_lo, pe_hi, digest, e, P]
    dup1                     ; [e_lo, e_lo, pe_hi, digest, e, P]
    push mem_z + 0x20        ; [mem_z+0x20, e_lo, e_lo, pe_hi, digest, e, P]
    mstore                   ; [e_lo, pe_hi, digest, e, P]

    push mem_leaf + 0x20     ; [mem_leaf+0x20, e_lo, pe_hi, digest, e, P]
    mstore                   ; [pe_hi, digest, e, P]
    push leaf_type           ; [leaf_type, pe_hi, digest, e, P]
    or                       ; [leaf_w0, digest, e, P]
    push mem_leaf            ; [mem_leaf, leaf_w0, digest, e, P]
    mstore                   ; [digest, e, P]

    ;; Run the {V} chains in {V // PER} passes of {PER} chains (one digest byte per pass).
    push 0                   ; [ptr, digest, e, P]
    push 0                   ; [i, ptr, digest, e, P]

pass:                        ; [i, ptr, digest, e, P]
    dup3                     ; [digest, i, ptr, digest, e, P]
    dup2                     ; [i, digest, i, ptr, digest, e, P]
    push 2                   ; [2, i, digest, i, ptr, digest, e, P]
    shr                      ; [i/4, digest, i, ptr, digest, e, P]
    byte                     ; [d, i, ptr, digest, e, P]

    ;; threes has a bit set at positions 6, 4, 2, 0 where the corresponding digit is 3.
    dup1                     ; [d, d, i, ptr, digest, e, P]
    push 1                   ; [1, d, d, i, ptr, digest, e, P]
    shr                      ; [d>>1, d, i, ptr, digest, e, P]
    dup2                     ; [d, d>>1, d, i, ptr, digest, e, P]
    and                      ; [threes, d, i, ptr, digest, e, P]
    swap2                    ; [i, d, threes, ptr, digest, e, P]

    %chain(0)                ; [i, d, threes, ptr, digest, e, P]
    %chain(1)                ; [i, d, threes, ptr, digest, e, P]
    %chain(2)                ; [i, d, threes, ptr, digest, e, P]
    %chain(3)                ; [i, d, threes, ptr, digest, e, P]

    swap2                    ; [threes, d, i, ptr, digest, e, P]
    pop                      ; [d, i, ptr, digest, e, P]
    pop                      ; [i, ptr, digest, e, P]
    swap1                    ; [ptr, i, digest, e, P]
    push {PER * N}           ; [80, ptr, i, digest, e, P]
    add                      ; [ptr, i, digest, e, P]
    swap1                    ; [i, ptr, digest, e, P]
    dup1                     ; [i, i, ptr, digest, e, P]
    push chain_count         ; [chain_count, i, i, ptr, digest, e, P]
    xor                      ; [done, i, ptr, digest, e, P]
    jumpi @pass              ; [i, ptr, digest, e, P]

    pop                      ; [ptr, digest, e, P]
    pop                      ; [digest, e, P]
    pop                      ; [e, P]

    ;; One-time public key: Keccak-256(P || ADRSc(WOTS_PK, e) || {V} chain ends).
    push leaf_size           ; [leaf_size, e, P]
    push mem_leaf            ; [mem_leaf, leaf_size, e, P]
    keccak256                ; [node, e, P]

;;; ----------------------------------------------------------------------------
;;; MERKLE PATH AND ROOT COMPARISON --------------------------------------------
;;; ----------------------------------------------------------------------------

    ;; Word 0 of every tree hash input is constant: P || 0^9 || typ=TREE(2) || 0^2.
    swap2                    ; [P, e, node]
    push tree_type           ; [tree_type, P, e, node]
    or                       ; [tree_w0, e, node]
    push mem_x               ; [mem_x, tree_w0, e, node]
    mstore                   ; [e, node]

    push 1                   ; [lvl, e, node]

level:                       ; [lvl, e, node]
    ;; Word 1 at mem_x + 0x20: 0^2 || BE_32(lvl) || BE_32(e >> 1) || 0^22.
    dup2                     ; [e, lvl, e, node]
    push 1                   ; [1, e, lvl, e, node]
    shr                      ; [parent, lvl, e, node]
    dup1                     ; [parent, parent, lvl, e, node]
    push 176                 ; [176, parent, parent, lvl, e, node]
    shl                      ; [parent<<176, parent, lvl, e, node]
    dup3                     ; [lvl, parent<<176, parent, lvl, e, node]
    push 208                 ; [208, lvl, parent<<176, parent, lvl, e, node]
    shl                      ; [lvl<<208, parent<<176, parent, lvl, e, node]
    or                       ; [word1, parent, lvl, e, node]
    push mem_x + 0x20        ; [mem_x+0x20, word1, parent, lvl, e, node]
    mstore                   ; [parent, lvl, e, node]

    ;; node is a right child when e is odd (s = {N}, else 0); xor swaps node_left and node_right.
    swap2                    ; [e, lvl, parent, node]
    push 1                   ; [1, e, lvl, parent, node]
    and                      ; [bit, lvl, parent, node]
    push {N}                 ; [20, bit, lvl, parent, node]
    mul                      ; [s, lvl, parent, node]
    swap3                    ; [node, lvl, parent, s]
    dup4                     ; [s, node, lvl, parent, s]
    push node_left           ; [node_left, s, node, lvl, parent, s]
    xor                      ; [node_pos, node, lvl, parent, s]
    mstore                   ; [lvl, parent, s]

    swap2                    ; [s, parent, lvl]
    push node_right          ; [node_right, s, parent, lvl]
    xor                      ; [sib_pos, parent, lvl]
    dup3                     ; [lvl, sib_pos, parent, lvl]
    push {N}                 ; [20, lvl, sib_pos, parent, lvl]
    mul                      ; [20*lvl, sib_pos, parent, lvl]
    push sig_siblings - {N}  ; [sibs-20, 20*lvl, sib_pos, parent, lvl]
    add                      ; [ost, sib_pos, parent, lvl]
    push {N}                 ; [20, ost, sib_pos, parent, lvl]
    swap2                    ; [sib_pos, ost, 20, parent, lvl]
    calldatacopy             ; [parent, lvl]

    push {pair_len:#x}       ; [0x52, parent, lvl]
    push mem_x               ; [mem_x, 0x52, parent, lvl]
    keccak256                ; [node, parent, lvl]

    swap2                    ; [lvl, parent, node]
    push 1                   ; [1, lvl, parent, node]
    add                      ; [lvl, parent, node]
    dup1                     ; [lvl, lvl, parent, node]
    push {H + 1}             ; [33, lvl, lvl, parent, node]
    xor                      ; [done, lvl, parent, node]
    jumpi @level             ; [lvl, parent, node]

    pop                      ; [parent, node]
    pop                      ; [node]

    ;; Compare the top {N} bytes of node with calldata root (at 0x24) branchlessly.
    push 0x24                ; [0x24, node]
    calldataload             ; [root, node]
    xor                      ; [diff]
    push {shift}             ; [96, diff]
    shr                      ; [diff>>96]
    iszero                   ; [ok]
    push 0                   ; [0, ok]
    mstore                   ; []
    push 32                  ; [32]
    push 0                   ; [0, 32]
    return                   ; []

ret_false:                   ; [...]
    push 0                   ; [0, ...]
    push 0                   ; [0, 0, ...]
    mstore                   ; [...]
    push 32                  ; [32, ...]
    push 0                   ; [0, 32, ...]
    return                   ; [...]

revert:                      ; [...]
    push 0                   ; [0, ...]
    push 0                   ; [0, 0, ...]
    revert                   ; [...]

;;; ----------------------------------------------------------------------------
;;; CHAIN MACROS ---------------------------------------------------------------
;;; ----------------------------------------------------------------------------

;;; chain runs the chain at lane j (0..3, MSB-first) of digest byte d.
#define %chain(j) {{         ; [i, d, threes, ptr]
    dup4                     ; [ptr, i, d, threes, ptr]
    push sig_values + {N} * $j ; [sig_values+20j, ptr, i, d, threes, ptr]
    add                      ; [cd_off, i, d, threes, ptr]
    calldataload             ; [v, i, d, threes, ptr]

    dup4                     ; [threes, v, i, d, threes, ptr]
    push 0x40 >> (2 * $j)    ; [low, threes, v, i, d, threes, ptr]
    and                      ; [is3, v, i, d, threes, ptr]
    jumpi @end               ; [v, i, d, threes, ptr]

    dup3                     ; [d, v, i, d, threes, ptr]
    push 0x80 >> (2 * $j)    ; [high, d, v, i, d, threes, ptr]
    and                      ; [is2, v, i, d, threes, ptr]
    jumpi @from2             ; [v, i, d, threes, ptr]

    dup3                     ; [d, v, i, d, threes, ptr]
    push 0x40 >> (2 * $j)    ; [low, d, v, i, d, threes, ptr]
    and                      ; [is1, v, i, d, threes, ptr]
    jumpi @from1             ; [v, i, d, threes, ptr]

    %step(mem_z)             ; [v, i, d, threes, ptr]
from1:                       ; [v, i, d, threes, ptr]
    %step(mem_y)             ; [v, i, d, threes, ptr]
from2:                       ; [v, i, d, threes, ptr]
    %step(mem_x)             ; [v, i, d, threes, ptr]
end:                         ; [v, i, d, threes, ptr]

    dup5                     ; [ptr, v, i, d, threes, ptr]
    push mem_ends + {N} * $j ; [mem_ends+20j, ptr, v, i, d, threes, ptr]
    add                      ; [out_off, v, i, d, threes, ptr]
    mstore                   ; [i, d, threes, ptr]
    push 1                   ; [1, i, d, threes, ptr]
    add                      ; [i, d, threes, ptr]
}}

;;; step hashes value v of chain i once in buffer buf (pre-loaded with P, e, and pos).
#define %step(buf) {{        ; [v, i]
    push $buf + {adrs_payload:#x} ; [buf+0x2a, v, i]
    mstore                   ; [i]
    dup1                     ; [i, i]
    push $buf + 0x25         ; [buf+0x25, i, i]
    mstore8                  ; [i]
    push {step_len:#x}       ; [0x3e, i]
    push $buf                ; [buf, 0x3e, i]
    keccak256                ; [v, i]
}}
"""


def ctor_eas_source():
    """Minimal 10-byte Prague constructor (`asm/ctor.eas`) deploying `asm/main.eas`."""
    return f""";;; Minimal Prague constructor for the leanXMSS verifier (generated by evm/gen.py).

#pragma target "{EVM_VERSION}"

    push len(code)           ; [len]
    dup1                     ; [len, len]
    push @code               ; [offset, len, len]
    push 0                   ; [dest, offset, len, len]
    codecopy                 ; [len]
    push 0                   ; [ptr, len]
    return                   ; []

#bytes code: .assemble("main.eas")
"""


# ---------------------------------------------------------------- Solidity package & manifest

def interface_solidity_source():
    return f"""// SPDX-License-Identifier: MIT OR Apache-2.0
// Generated by evm/gen.py. leanXMSS: {scheme.BITS} bits (hash values of {N} bytes), tree height {H};
// WOTS+C {V} chains of length {W}, target sum {T}.
pragma solidity ^0.8.20;

/// @title ILeanXmss
/// @notice Interface of the standalone leanXMSS verifier runtime (`evm/bytecode/leanxmss.hex`).
/// @dev Public key `P || root` is two `bytes{N}` values (low {32 - N} padding bytes on the wire must be zero);
///      message `m0 || m1` is {xmss.MSG_LEN} bytes (`bytes32` + `bytes{TAIL}`, low {32 - TAIL} padding bytes of `m1`
///      must be zero); the {SIG}-byte signature, which begins with the 4-byte big-endian leaf index, must sit at
///      canonical ABI offset {SIG_AT - 36:#x} (calldata byte {SIG_AT:#x}). Invalid signatures (including wrong
///      lengths) return `false`; malformed calldata or non-zero `callvalue` reverts.
interface ILeanXmss {{
    function verify(
        bytes{N} P,
        bytes{N} root,
        bytes32 m0,
        bytes{TAIL} m1,
        bytes calldata sig
    ) external pure returns (bool);
}}
"""


def library_solidity_source(runtime):
    rt_hash = "0x" + K(runtime).hex()
    return f"""// SPDX-License-Identifier: MIT OR Apache-2.0
// Generated by evm/gen.py. leanXMSS: {scheme.BITS} bits (hash values of {N} bytes), tree height {H};
// WOTS+C {V} chains of length {W}, target sum {T}.
pragma solidity ^0.8.20;

import {{ILeanXmss}} from "./ILeanXmss.sol";

/// @title LeanXmss
/// @notice Typed internal library for verifying leanXMSS signatures against the canonical verifier runtime.
/// @dev Calls the standalone verifier runtime (`evm/bytecode/leanxmss.hex`, {len(runtime)} bytes, assembled from
///      `evm/asm/main.eas` with geas {GEAS_VERSION}). Callers should validate the verifier address once at
///      deployment via `requireValidVerifier` (or deploy via `LeanXmssDeployer`) so `extcodehash` is pinned
///      to `RUNTIME_CODEHASH`. Deployed bytecode uses PUSH0 (EIP-3855, Shanghai+).
library LeanXmss {{
    /// @notice Exact byte length of a leanXMSS signature: leaf index (4, big-endian) || R ({N}) ||
    ///         {V} chain values ({V * N}) || {H} siblings ({H * N}).
    uint256 internal constant SIGNATURE_BYTES = {SIG};

    /// @notice Keccak-256 codehash of `evm/bytecode/leanxmss.hex` ({len(runtime)} bytes).
    bytes32 internal constant RUNTIME_CODEHASH = {rt_hash};

    /// @notice Thrown when a verifier address does not hold the exact expected runtime bytecode.
    error InvalidVerifierCodehash(address verifier, bytes32 actual, bytes32 expected);

    /// @notice Returns true iff `verifier` holds the exact pinned verifier runtime bytecode.
    function isValidVerifier(address verifier) internal view returns (bool) {{
        return verifier.codehash == RUNTIME_CODEHASH;
    }}

    /// @notice Validates that `verifier` holds the exact pinned runtime and returns it typed as `ILeanXmss`.
    function requireValidVerifier(address verifier) internal view returns (ILeanXmss) {{
        bytes32 actual = verifier.codehash;
        if (actual != RUNTIME_CODEHASH) {{
            revert InvalidVerifierCodehash(verifier, actual, RUNTIME_CODEHASH);
        }}
        return ILeanXmss(verifier);
    }}

    /// @notice Verifies a {SIG}-byte signature in calldata for the {xmss.MSG_LEN}-byte message `m0 || m1`.
    /// @dev `verifier` MUST be trusted (checked once via `requireValidVerifier` or deployed via `LeanXmssDeployer`);
    ///      this pure helper does not check `verifier.codehash`.
    function verify(
        ILeanXmss verifier,
        bytes{N} P,
        bytes{N} root,
        bytes32 m0,
        bytes{TAIL} m1,
        bytes calldata sig
    ) internal pure returns (bool) {{
        if (sig.length != SIGNATURE_BYTES) return false;
        return verifier.verify(P, root, m0, m1, sig);
    }}

    /// @notice Verifies `verifier.codehash == RUNTIME_CODEHASH` and then checks a {SIG}-byte calldata signature.
    /// @dev Convenience entry point when `verifier` is not a validated immutable; reverts with `InvalidVerifierCodehash`
    ///      if `verifier` does not hold the pinned runtime bytecode.
    function verifyChecked(
        address verifier,
        bytes{N} P,
        bytes{N} root,
        bytes32 m0,
        bytes{TAIL} m1,
        bytes calldata sig
    ) internal view returns (bool) {{
        return verify(requireValidVerifier(verifier), P, root, m0, m1, sig);
    }}

    /// @notice Verifies a {SIG}-byte signature in memory for the {xmss.MSG_LEN}-byte message `m0 || m1`.
    /// @dev `verifier` MUST be trusted (checked once via `requireValidVerifier` or deployed via `LeanXmssDeployer`);
    ///      this pure helper does not check `verifier.codehash`.
    function verifyMemory(
        ILeanXmss verifier,
        bytes{N} P,
        bytes{N} root,
        bytes32 m0,
        bytes{TAIL} m1,
        bytes memory sig
    ) internal pure returns (bool) {{
        if (sig.length != SIGNATURE_BYTES) return false;
        return verifier.verify(P, root, m0, m1, sig);
    }}
}}
"""


def deployer_solidity_source(runtime, initcode):
    init_hash = "0x" + K(initcode).hex()
    return f"""// SPDX-License-Identifier: MIT OR Apache-2.0
// Generated by evm/gen.py.
pragma solidity ^0.8.20;

import {{ILeanXmss}} from "./ILeanXmss.sol";
import {{LeanXmss}} from "./LeanXmss.sol";

/// @title LeanXmssDeployer
/// @notice Minimal deployer for the canonical standalone leanXMSS verifier (`evm/bytecode/leanxmss.hex`).
/// @dev Uses raw 10-byte Prague initcode + {len(runtime)}-byte runtime ({len(initcode)} bytes total, requires PUSH0 /
///      EIP-3855), avoiding any dummy Solidity `deployedBytecode` artifact.
library LeanXmssDeployer {{
    /// @notice Keccak-256 hash of `initCode()` (for CREATE2 address derivation).
    bytes32 internal constant INIT_CODE_HASH = {init_hash};

    /// @notice Thrown if deployment fails or produces an unexpected runtime codehash.
    error DeploymentFailed();

    /// @notice Returns the exact {len(initcode)}-byte creation code that deploys `evm/bytecode/leanxmss.hex`.
    function initCode() internal pure returns (bytes memory) {{
        return hex"{initcode.hex()}";
    }}

    /// @notice Deploys a fresh standalone verifier instance via CREATE and verifies its `extcodehash`.
    function deploy() internal returns (ILeanXmss verifier) {{
        bytes memory code = initCode();
        address addr;
        assembly {{
            addr := create(0, add(code, 32), mload(code))
        }}
        if (addr == address(0) || addr.codehash != LeanXmss.RUNTIME_CODEHASH) {{
            revert DeploymentFailed();
        }}
        verifier = ILeanXmss(addr);
    }}

    /// @notice Deploys a standalone verifier instance via CREATE2 with `salt` and verifies its `extcodehash`.
    function deployDeterministic(bytes32 salt) internal returns (ILeanXmss verifier) {{
        bytes memory code = initCode();
        address addr;
        assembly {{
            addr := create2(0, add(code, 32), mload(code), salt)
        }}
        if (addr == address(0) || addr.codehash != LeanXmss.RUNTIME_CODEHASH) {{
            revert DeploymentFailed();
        }}
        verifier = ILeanXmss(addr);
    }}

    /// @notice Computes the deterministic CREATE2 address for a given `deployer` and `salt`.
    function computeAddress(address deployer, bytes32 salt) internal pure returns (address) {{
        return address(uint160(uint256(keccak256(abi.encodePacked(bytes1(0xff), deployer, salt, INIT_CODE_HASH)))));
    }}
}}
"""


def bytecode_manifest(runtime, initcode, main_eas, ctor_eas):
    return json.dumps({
        "verifier": "LeanXmss",
        "assembler": "geas",
        "geas_version": GEAS_VERSION,
        "evm_version": EVM_VERSION,
        "byte_length": len(runtime),
        "sha256": hashlib.sha256(runtime).hexdigest(),
        "keccak256": K(runtime).hex(),
        "initcode_byte_length": len(initcode),
        "initcode_sha256": hashlib.sha256(initcode).hexdigest(),
        "initcode_keccak256": K(initcode).hex(),
        "main_eas_sha256": hashlib.sha256(main_eas.encode()).hexdigest(),
        "ctor_eas_sha256": hashlib.sha256(ctor_eas.encode()).hexdigest(),
        "selector": "0x" + SELECTOR.hex(),
        "abi": ABI_FULL,
        "n": N,
        "height": H,
        "wots": [V, W, T],
        "public_key_bytes": 2 * N,
        "message_bytes": xmss.MSG_LEN,
        "signature_bytes": SIG,
    }, indent=1) + "\n"


# ---------------------------------------------------------------- Foundry tests

# Calibrated warm-call gas helper: subtracts a 1-byte STOP contract call and adds 100 (warm STATICCALL).
RUN = """    function rawStaticcall(address a, bytes memory cd) internal view returns (bool ok, uint256 rawGas) {
        assembly {
            let ptr := add(cd, 32)
            let len := mload(cd)
            mstore(0, 2)
            let g0 := gas()
            let success := staticcall(gas(), a, ptr, len, 0, 32)
            rawGas := sub(g0, gas())
            ok := and(and(success, eq(returndatasize(), 32)), eq(mload(0), 1))
        }
    }

    function run(bytes memory cd) internal view returns (bool ok, uint256 used) {
        uint256 rawTarget;
        uint256 rawEmpty;
        (ok, rawTarget) = rawStaticcall(address(v), cd);
        (, rawEmpty) = rawStaticcall(emptyStop, cd);
        used = rawTarget - rawEmpty + 100;
    }

    function deployStop() internal returns (address a) {
        // Minimal 1-byte runtime `0x00` (STOP): initcode `6001600a5f3960015ff300`
        bytes memory init = hex"6001600a5f3960015ff300";
        assembly {
            a := create(0, add(init, 32), mload(init))
        }
        require(a != address(0), "deployStop failed");
    }
"""


def test_source(vectors, rejected, root_cmp_rejected):
    """The test of the verifier. `vectors` (accepted), `rejected` (off-sum and root-bit rejects), and
    `root_cmp_rejected` (sum-T signatures whose recomputed root differs from the supplied root by a single bit,
    exercising the full 160-bit width of the final root comparison)."""
    at_len = SIG_AT - 32                        # the length word of the signature in the calldata

    def args(pk, m):                            # P, root, m0, m1
        return (f'bytes{N}(hex"{pk[:N].hex()}"), bytes{N}(hex"{pk[N:].hex()}"), '
                f'bytes32(hex"{m[:32].hex()}"), bytes{TAIL}(hex"{m[32:].hex()}")')

    cases = ""
    for label, pk, e, m, sig in vectors:
        cases += f"""
    function test_{label}() public {{
        check("{label}", {args(pk, m)},
            hex"{sig.hex()}");
    }}
"""
    for label, pk, e, m, sig in rejected:
        cases += f"""
    function test_{label}() public view {{
        refused(abi.encodeCall(v.verify, ({args(pk, m)},
            hex"{sig.hex()}")), "{label}: accepted");
        require(!LeanXmss.verifyMemory(v, bytes{N}(hex"{pk[:N].hex()}"), bytes{N}(hex"{pk[N:].hex()}"),
            bytes32(hex"{m[:32].hex()}"), bytes{TAIL}(hex"{m[32:].hex()}"),
            hex"{sig.hex()}"), "{label}: library accepted");
    }}
"""
    for label, pk, e, m, sig in root_cmp_rejected:
        cases += f"""
    function test_{label}() public view {{
        bytes memory cd = abi.encodeCall(v.verify, ({args(pk, m)},
            hex"{sig.hex()}"));
        refused(cd, "{label}: accepted");
        (bool ok, uint256 used) = run(cd);
        require(!ok, "{label}: run accepted");
        // Must execute all chains and the Merkle path (reaching the final 160-bit root comparison),
        // not exit early at the ~600-gas codeword check.
        require(used > 15_000, "{label}: exited before final root comparison");
        require(!LeanXmss.verifyMemory(v, bytes{N}(hex"{pk[:N].hex()}"), bytes{N}(hex"{pk[N:].hex()}"),
            bytes32(hex"{m[:32].hex()}"), bytes{TAIL}(hex"{m[32:].hex()}"),
            hex"{sig.hex()}"), "{label}: library accepted");
    }}
"""
    _, pk0, _, m0, sig0 = vectors[0]
    w = lambda x: "0x" + x.ljust(32, bytes(1)).hex()
    _, fold, total, _ = digit_sum()
    fold = ("\n" + " " * 12).join(fold)
    return f"""// SPDX-License-Identifier: MIT OR Apache-2.0
// Generated by evm/gen.py.
pragma solidity 0.8.39;

import {{ILeanXmss}} from "../src/ILeanXmss.sol";
import {{LeanXmss}} from "../src/LeanXmss.sol";
import {{LeanXmssDeployer}} from "../src/LeanXmssDeployer.sol";

contract LeanXmssTest {{
    event log_named_uint(string key, uint256 val);

    ILeanXmss v;
    address emptyStop;

    function setUp() public {{
        v = LeanXmssDeployer.deploy();
        emptyStop = deployStop();
        require(LeanXmss.isValidVerifier(address(v)), "deployed verifier codehash mismatch");
        require(address(LeanXmss.requireValidVerifier(address(v))) == address(v), "requireValidVerifier failed");
    }}

{RUN}
    /// The call returns false: it neither returns true nor reverts.
    function refused(bytes memory cd, string memory what) internal view {{
        address a = address(v);
        bool success;
        uint256 size;
        uint256 value;
        assembly {{
            mstore(0, 1)
            success := staticcall(gas(), a, add(cd, 32), mload(cd), 0, 32)
            size := returndatasize()
            value := mload(0)
        }}
        require(success, string.concat(what, " (the call reverts)"));
        require(size == 32 && value == 0, what);
    }}

    /// The call reverts.
    function reverts(bytes memory cd, string memory what) internal view {{
        (bool success,) = address(v).staticcall(cd);
        require(!success, what);
    }}

    /// External trampoline to exercise the `bytes calldata` overload of `LeanXmss.verify`.
    function verifyViaCalldataLib(
        bytes{N} P,
        bytes{N} root,
        bytes32 m0,
        bytes{TAIL} m1,
        bytes calldata sig
    ) external view returns (bool) {{
        return LeanXmss.verify(v, P, root, m0, m1, sig);
    }}

    /// The call with one bit of its calldata flipped (byte `pos`, bit `bit`) is rejected: it reverts if `revert_`,
    /// else it returns false.
    function flipped(bytes memory cd, uint256 pos, uint256 bit, bool revert_) internal view {{
        cd[pos] ^= bytes1(uint8(1 << bit));
        if (revert_) reverts(cd, "a call with an out-of-range head byte set does not revert");
        else refused(cd, "a tampered call is accepted");
        cd[pos] ^= bytes1(uint8(1 << bit));
    }}

    function check(string memory label, bytes{N} P, bytes{N} root, bytes32 m0, bytes{TAIL} m1, bytes memory sig) internal {{
        bytes memory cd = abi.encodeCall(v.verify, (P, root, m0, m1, sig));
        (bool ok,) = run(cd);                      // warms both accounts
        require(ok, "a valid signature is rejected");
        uint256 used;
        (ok, used) = run(cd);
        require(ok);
        require(LeanXmss.verifyMemory(v, P, root, m0, m1, sig),
            "LeanXmss.verifyMemory rejected valid sig");
        require(this.verifyViaCalldataLib(P, root, m0, m1, sig),
            "LeanXmss.verify (calldata) rejected valid sig");
        uint256 zeros;
        for (uint256 i = 0; i < cd.length; i++) if (cd[i] == 0) zeros++;
        emit log_named_uint(string.concat(label, ": signature bytes"), sig.length);
        emit log_named_uint(string.concat(label, ": calldata bytes"), cd.length);
        emit log_named_uint(string.concat(label, ": calldata zero bytes"), zeros);
        emit log_named_uint(string.concat(label, ": execution gas (call, warm)"), used);
        // the calldata: selector, P at 4, root at 36, m0 at 68, m1 at 100, offset at 132, length at {at_len},
        // the signature at {SIG_AT} (its leaf index first)
        // every bit of P, root, m0 and m1: of the {N} bytes of P and root, of m0 and of the {TAIL} bytes of m1, false;
        // of the {32 - N} low bytes of P and root and the {32 - TAIL} low bytes of m1, a revert
        for (uint256 i = 0; i < 1024; i++)
            flipped(cd, 4 + i / 8, i % 8,
                (i < 512 && (i / 8) % 32 >= {N}) ||
                (i >= 768 && (i / 8) % 32 >= {TAIL}));
        reverts(abi.encodePacked(v.verify.selector, bytes32(P), bytes32(root) | bytes32(uint256(type(uint{8 * (32 - N)}).max)),
                m0, bytes32(m1), uint256({SIG_AT - 36:#x}), uint256(sig.length), sig),
            "a root with its low bytes set does not revert");
        reverts(abi.encodePacked(v.verify.selector, bytes32(P) | bytes32(uint256(type(uint{8 * (32 - N)}).max)), bytes32(root),
                m0, bytes32(m1), uint256({SIG_AT - 36:#x}), uint256(sig.length), sig),
            "a P with its low bytes set does not revert");
        reverts(abi.encodePacked(v.verify.selector, bytes32(P), bytes32(root), m0,
                bytes32(m1) | bytes32(uint256(type(uint{8 * (32 - TAIL)}).max)), uint256({SIG_AT - 36:#x}), uint256(sig.length), sig),
            "an m1 with its low bytes set does not revert");
        // a bit of every byte of the signature, and every bit of its leaf index
        for (uint256 i = 0; i < sig.length; i++) flipped(cd, {SIG_AT} + i, i % 8, false);
        for (uint256 i = 0; i < 32; i++) flipped(cd, {SIG_AT} + i / 8, i % 8, false);
        (ok,) = run(cd);
        require(ok);
        // other lengths, the bytes of the call left as they are: the length word alone, one less and one more
        uint256 len = sig.length;
        assembly {{
            mstore(add(cd, {at_len + 32}), sub(len, 1))
        }}
        refused(cd, "a signature declared one byte shorter is accepted");
        assembly {{
            mstore(add(cd, {at_len + 32}), add(len, 1))
        }}
        refused(cd, "a signature declared one byte longer is accepted");
        assembly {{
            mstore(add(cd, {at_len + 32}), len)
        }}
        // the call cut short: the ABI decoder reverts
        uint256 size = cd.length;
        assembly {{
            mstore(cd, sub(size, 32))
        }}
        reverts(cd, "a call cut short does not revert");
        assembly {{
            mstore(cd, size)
        }}
        (ok,) = run(cd);
        require(ok);
        // the signature at another offset, a word after its place: valid ABI, but not the verifier's
        reverts(abi.encodePacked(v.verify.selector, bytes32(P), bytes32(root), m0, bytes32(m1),
                uint256({SIG_AT - 4:#x}), uint256(0), len, sig),
            "a signature at another offset does not revert");
        // and re-encoded: one byte more, one byte less
        refused(abi.encodeCall(v.verify, (P, root, m0, m1, bytes.concat(sig, hex"00"))), "a longer signature is accepted");
        require(!LeanXmss.verifyMemory(v, P, root, m0, m1, bytes.concat(sig, hex"00")),
            "library accepted longer signature");
        assembly {{
            mstore(sig, sub(mload(sig), 1))
        }}
        refused(abi.encodeCall(v.verify, (P, root, m0, m1, sig)), "a shorter signature is accepted");
        require(!LeanXmss.verifyMemory(v, P, root, m0, m1, sig),
            "library accepted shorter signature");
    }}

    /// Tests selector, callvalue, short/overflow/unpadded/trailing calldata, CREATE2 deployer, and codehash pinning.
    function test_abi_deployer_and_library() public {{
        bytes memory cd = abi.encodeCall(v.verify, ({args(pk0, m0)}, hex"{sig0.hex()}"));

        // Short calldata reverts (empty, selector-only, 1 byte short of ABI head)
        reverts(hex"", "empty calldata did not revert");
        reverts(abi.encodePacked(v.verify.selector), "4-byte calldata did not revert");
        reverts(new bytes({SIG_AT - 1}), "short ABI head did not revert");

        // Empty signature (sigLen == 0 at exact {SIG_AT}-byte calldata) returns false
        refused(abi.encodePacked(v.verify.selector, bytes32({w(pk0[:N])}), bytes32({w(pk0[N:])}),
            bytes32({w(m0[:32])}), bytes32({w(m0[32:])}), uint256({SIG_AT - 36:#x}), uint256(0)),
            "empty signature was accepted");

        // Overflowing sigLen values revert (2^64, 2^256 - {SIG_AT:#x}, 2^256 - 1)
        uint256[3] memory badLens = [uint256(1) << 64, type(uint256).max - {SIG_AT - 1}, type(uint256).max];
        for (uint256 i = 0; i < badLens.length; i++) {{
            uint256 badLen = badLens[i];
            assembly {{ mstore(add(cd, {at_len + 32}), badLen) }}
            reverts(cd, "overflowing sigLen did not revert");
        }}
        assembly {{ mstore(add(cd, {at_len + 32}), {SIG}) }}

        // Wrong selector reverts (flip each selector byte)
        for (uint256 i = 0; i < 4; i++) {{
            cd[i] ^= 0x01;
            reverts(cd, "wrong selector did not revert");
            cd[i] ^= 0x01;
        }}

        // Non-zero callvalue reverts
        (bool paidOk,) = address(v).call{{value: 1}}(cd);
        require(!paidOk, "non-zero callvalue did not revert");

        // Exact unpadded signature bytes ({SIG_AT:#x} + {SIG} = {SIG_AT + SIG} B) are accepted
        bytes memory unpadded = abi.encodePacked(
            v.verify.selector,
            bytes32({w(pk0[:N])}),
            bytes32({w(pk0[N:])}),
            bytes32({w(m0[:32])}),
            bytes32({w(m0[32:])}),
            uint256({SIG_AT - 36:#x}),
            uint256({SIG}),
            hex"{sig0.hex()}"
        );
        require(unpadded.length == {SIG_AT + SIG}, "unexpected unpadded length");
        (bool ok,) = run(unpadded);
        require(ok, "unpadded tail was rejected");

        // One byte shorter than declared sigLen reverts
        assembly {{ mstore(unpadded, sub(mload(unpadded), 1)) }}
        reverts(unpadded, "truncated declared signature did not revert");

        // Extra trailing bytes after the signature are tolerated (accepted)
        (ok,) = run(bytes.concat(cd, hex"deadbeef"));
        require(ok, "extra trailing bytes were rejected");

        // Deterministic CREATE2 deployment matches predicted address and RUNTIME_CODEHASH; duplicate salt reverts
        bytes32 salt = keccak256("leanXMSS-v1");
        address predicted = LeanXmssDeployer.computeAddress(address(this), salt);
        ILeanXmss det = LeanXmssDeployer.deployDeterministic(salt);
        require(address(det) == predicted, "CREATE2 address mismatch");
        require(LeanXmss.isValidVerifier(address(det)), "CREATE2 codehash mismatch");
        require(det.verify({args(pk0, m0)}, hex"{sig0.hex()}"), "CREATE2 verifier failed");
        (bool dupOk, bytes memory dupErr) = address(this).call{{gas: 250_000}}(abi.encodeCall(this.deployDetExternal, (salt)));
        require(!dupOk && dupErr.length == 4 && bytes4(dupErr) == LeanXmssDeployer.DeploymentFailed.selector,
            "duplicate CREATE2 salt did not revert with DeploymentFailed");

        // Exact-length invalid signature rejected through calldata library & verifyChecked
        bytes memory badSig = hex"{sig0.hex()}";
        badSig[badSig.length - 1] ^= 0x01;
        require(!this.verifyViaCalldataLib(bytes{N}(hex"{pk0[:N].hex()}"), bytes{N}(hex"{pk0[N:].hex()}"),
            bytes32(hex"{m0[:32].hex()}"), bytes{TAIL}(hex"{m0[32:].hex()}"), badSig),
            "calldata library accepted exact-length invalid sig");
        require(this.verifyCheckedExternal(address(v), bytes{N}(hex"{pk0[:N].hex()}"), bytes{N}(hex"{pk0[N:].hex()}"),
            bytes32(hex"{m0[:32].hex()}"), bytes{TAIL}(hex"{m0[32:].hex()}"), hex"{sig0.hex()}"),
            "verifyChecked rejected valid sig");
        require(!this.verifyCheckedExternal(address(v), bytes{N}(hex"{pk0[:N].hex()}"), bytes{N}(hex"{pk0[N:].hex()}"),
            bytes32(hex"{m0[:32].hex()}"), bytes{TAIL}(hex"{m0[32:].hex()}"), badSig),
            "verifyChecked accepted invalid sig");

        // Non-boolean return word (2) from a bad contract reverts on ABI bool decoding
        bytes memory badBoolInit = hex"60088060095f395ff360025f5260205ff3";
        address badBoolAddr;
        assembly {{ badBoolAddr := create(0, add(badBoolInit, 32), mload(badBoolInit)) }}
        require(badBoolAddr != address(0), "badBool deploy failed");
        (bool badBoolCallOk,) = address(this).staticcall{{gas: 200_000}}(abi.encodeCall(this.verifyMemoryAgainst, (
            ILeanXmss(badBoolAddr), bytes{N}(hex"{pk0[:N].hex()}"), bytes{N}(hex"{pk0[N:].hex()}"),
            bytes32(hex"{m0[:32].hex()}"), bytes{TAIL}(hex"{m0[32:].hex()}"), hex"{sig0.hex()}"
        )));
        require(!badBoolCallOk, "non-boolean returndata (2) did not revert");

        // Codehash check rejects arbitrary contracts / EOAs with exact InvalidVerifierCodehash selector
        require(!LeanXmss.isValidVerifier(address(this)), "accepted test contract as verifier");
        require(!LeanXmss.isValidVerifier(emptyStop), "accepted STOP contract as verifier");
        require(!LeanXmss.isValidVerifier(address(0xdead)), "accepted EOA as verifier");
        (bool checkOk, bytes memory checkErr) = address(this).staticcall(abi.encodeCall(this.checkRequireValid, (address(this))));
        require(!checkOk && checkErr.length >= 4 && bytes4(checkErr) == LeanXmss.InvalidVerifierCodehash.selector,
            "requireValidVerifier did not revert with InvalidVerifierCodehash");
        (bool checkedCallOk, bytes memory checkedErr) = address(this).staticcall(abi.encodeCall(
            this.verifyCheckedExternal, (address(this), bytes{N}(hex"{pk0[:N].hex()}"), bytes{N}(hex"{pk0[N:].hex()}"),
            bytes32(hex"{m0[:32].hex()}"), bytes{TAIL}(hex"{m0[32:].hex()}"), hex"{sig0.hex()}")));
        require(!checkedCallOk && checkedErr.length >= 4 && bytes4(checkedErr) == LeanXmss.InvalidVerifierCodehash.selector,
            "verifyChecked did not revert with InvalidVerifierCodehash");
    }}

    function checkRequireValid(address candidate) external view returns (ILeanXmss) {{
        return LeanXmss.requireValidVerifier(candidate);
    }}

    function deployDetExternal(bytes32 salt) external returns (ILeanXmss) {{
        return LeanXmssDeployer.deployDeterministic(salt);
    }}

    function verifyCheckedExternal(
        address verifier,
        bytes{N} P,
        bytes{N} root,
        bytes32 m0,
        bytes{TAIL} m1,
        bytes calldata sig
    ) external view returns (bool) {{
        return LeanXmss.verifyChecked(verifier, P, root, m0, m1, sig);
    }}

    function verifyMemoryAgainst(
        ILeanXmss target,
        bytes{N} P,
        bytes{N} root,
        bytes32 m0,
        bytes{TAIL} m1,
        bytes memory sig
    ) external pure returns (bool) {{
        return LeanXmss.verifyMemory(target, P, root, m0, m1, sig);
    }}
{cases}
    /// The sum of the digits as the verifier takes it (evm/gen.py: digit_sum).
    function lanes(uint256 d) internal pure returns (uint256 total) {{
        assembly {{
            {fold}
            total := {total}
        }}
    }}

    /// The sum of the {V} digits of {DB} bits, the first {N} bytes of the word, {PER} per byte, the most significant first, one by one.
    function plain(uint256 d) internal pure returns (uint256 total) {{
        for (uint256 i = 0; i < {V}; i++) total += (d >> (256 - {DB} * (i + 1))) & {W - 1};
    }}

    /// For each byte of the code, its 256 values, the other digits all 0, all {W - 1}, alternately {W - 1} and 0, or those
    /// of two hashes, the {256 - 8 * N} bits past the code all 0 or all 1; and 4,096 words of hashes.
    function test_digit_sum() public pure {{
        uint256 code = ((uint256(1) << {8 * N}) - 1) << {256 - 8 * N};
        uint256 alternate;
        for (uint256 i = 0; i < 256; i += 4) alternate |= uint256(3) << i;
        uint256[5] memory bases = [uint256(0), code, alternate, uint256(keccak256("base0")), uint256(keccak256("base1"))];
        for (uint256 b = 0; b < bases.length; b++) {{
            for (uint256 tail = 0; tail < 2; tail++) {{
                uint256 word = (bases[b] & code) | (tail == 0 ? 0 : (uint256(1) << {256 - 8 * N}) - 1);
                for (uint256 k = 0; k < {N}; k++) {{
                    uint256 pos = 256 - 8 * (k + 1);
                    uint256 cleared = word & ~(uint256(255) << pos);
                    for (uint256 x = 0; x < 256; x++) {{
                        uint256 w = cleared | (x << pos);
                        require(lanes(w) == plain(w), "the sum of the digits in lanes differs");
                    }}
                }}
            }}
        }}
        for (uint256 i = 0; i < 4096; i++) {{
            uint256 w = uint256(keccak256(abi.encode(i)));
            require(lanes(w) == plain(w), "the sum of the digits in lanes differs");
        }}
    }}
}}
"""


def message(tag, j):
    """Message `j` (bytes) of the series `tag`: the 40 first bytes of two hashes."""
    return (K(tag + j) + K(tag + j + b"+"))[:xmss.MSG_LEN]


# The keys of the vectors: their seeds, their ranges of leaf indices and the leaf indices they sign at. The third
# signs at 0x04030201, whose 4 bytes differ: it pins the byte order of the leaf index in the signature.
KEYS = [(bytes([9]) * 32, 0, 1023, (0, 677)),
        (bytes([7]) * 32, 2**H - 1024, 2**H - 1, (2**H - 1, 2**H - 1024 + 345)),
        (bytes([5]) * 32, 0x04030000, 0x040303ff, (0x04030201,))]


def make_vectors():
    """Signs the accepted, rejected, and final-root-comparison width test vectors."""
    vectors = []
    for key, (seed, first, last, indices) in enumerate(KEYS):
        pk, sk = xmss.keygen_range(seed, first, last)
        for j, e in zip((2 * key, 2 * key + 1), indices):
            m = message(b"message", bytes([j]))
            sig = xmss.sign(sk, e, m)
            before = calls
            check(xmss.verify(pk, m, sig) and calls - before == scheme.VERIFY_CALLS,
                  f"vector python_key{key}_{j} failed Python reference verification")
            vectors.append(("python_key%d_%d" % (key, j), pk, e, m, sig))
            if key == 1:
                second_key = pk, sk, e, m, sig
    check(vectors[-1][4][:4] == bytes([4, 3, 2, 1]), "the third key's leaf index is not 0x04030201")

    # Of the second key and its last message.
    pk, sk, e, m, sig = second_key
    S, P, prf = sk[:3]
    root = pk[N:]
    rejected = []
    R0 = int.from_bytes(xmss.keccak256(prf + P + xmss.FRAME + m + xmss.be32(e))[:N], "big")
    starts = xmss.wots_secrets(P, S, e)
    at_r = 4                                    # the randomizer, after the leaf index
    at_values = at_r + N
    at_path = at_values + V * N

    def resigned(total, c):
        """The valid signature with another randomizer, the first from R0 + c on (big-endian modulo 2^(8 N)) whose
        digest has digits of sum `total`, and its chains opened at those digits."""
        while sum(x := xmss.digits(P, root, e, m, R := ((R0 + c) % 2**(8 * N)).to_bytes(N, "big"))) != total:
            c += 1
        return sig[:at_r] + R + b"".join(xmss.chain(P, e, i, starts[i], 0, x[i]) for i in range(V)) + sig[at_path:]

    check(resigned(T, 0) == sig, "signer's randomizer is not the least from R0 reaching T")
    # Accepted: the signature at the next randomizer after the signer's whose digits sum to the target.
    second = resigned(T, (int.from_bytes(sig[at_r:at_values], "big") - R0) % 2**(8 * N) + 1)
    before = calls
    check(second != sig and xmss.verify(pk, m, second) and calls - before == scheme.VERIFY_CALLS,
          "second randomizer vector failed Python reference verification")
    vectors.append(("python_second_randomizer", pk, e, m, second))
    # Rejected: digits of a sum next to the target (one above is the direction of a forgery).
    for name, total in (("below", T - 1), ("above", T + 1)):
        off_sum = resigned(total, 0)
        check(len(off_sum) == SIG and not xmss.verify(pk, m, off_sum), f"off-sum {name} vector verified")
        x = xmss.digits(P, root, e, m, off_sum[at_r:at_values])
        ends = [xmss.chain(P, e, i, off_sum[at_values + N * i:at_values + N * (i + 1)], x[i], W - 1) for i in range(V)]
        path = [off_sum[at_path + N * z:at_path + N * (z + 1)] for z in range(H)]
        check(xmss.climb(P, xmss.th(P, xmss.adrs(xmss.WOTS_PK, e), b"".join(ends)), e, path) == root,
              f"off-sum {name} vector did not climb to root")
        rejected.append(("python_sum_" + name, pk, e, m, off_sum))
    # The key with its root one bit away, with the valid signature: a bit in every byte of the root, and its last.
    for bit in sorted({8 * byte + byte % 8 for byte in range(N)} | {8 * N - 1}):
        other = (int.from_bytes(root, "big") ^ (1 << bit)).to_bytes(N, "big")
        check(not xmss.verify(P + other, m, sig), f"root bit {bit} vector verified")
        rejected.append(("python_root_bit%d" % bit, P + other, e, m, sig))
    # Targeted final-root-comparison width vectors: sum-T digests under an altered root differing by a single bit
    # (LSB/MSB of the final byte, LSB of byte 18, and MSB of byte 0), opened with the real key/path so the verifier
    # executes every chain and Merkle level and must reject solely at the 160-bit root comparison.
    root_cmp_rejected = []
    for bit in (0, 7, 8, 8 * N - 1):
        other = (int.from_bytes(root, "big") ^ (1 << bit)).to_bytes(N, "big")
        c = 0
        while sum(x := xmss.digits(P, other, e, m, R := ((R0 + c) % 2**(8 * N)).to_bytes(N, "big"))) != T:
            c += 1
        forged = sig[:at_r] + R + b"".join(xmss.chain(P, e, i, starts[i], 0, x[i]) for i in range(V)) + sig[at_path:]
        check(len(forged) == SIG and not xmss.verify(P + other, m, forged),
              f"root_cmp bit {bit} vector verified")
        ends = [xmss.chain(P, e, i, forged[at_values + N * i:at_values + N * (i + 1)], x[i], W - 1) for i in range(V)]
        path = [forged[at_path + N * z:at_path + N * (z + 1)] for z in range(H)]
        recomputed = xmss.climb(P, xmss.th(P, xmss.adrs(xmss.WOTS_PK, e), b"".join(ends)), e, path)
        check(recomputed == root and (int.from_bytes(recomputed, "big") ^ int.from_bytes(other, "big")) == (1 << bit),
              f"root_cmp bit {bit} did not differ from recomputed root by exact bit {bit}")
        root_cmp_rejected.append((f"python_root_cmp_bit{bit}", P + other, e, m, forged))

    return vectors, rejected, root_cmp_rejected


def artifacts_and_vectors():
    """Returns `(files_dict, accepted_vectors)` for all generated EVM artifacts."""
    main_eas, ctor_eas, runtime, initcode = format_and_assemble_geas(main_eas_source(), ctor_eas_source())
    vectors, rejected, root_cmp_rejected = make_vectors()
    files = {
        "evm/asm/main.eas": main_eas,
        "evm/asm/ctor.eas": ctor_eas,
        "evm/bytecode/leanxmss.hex": runtime.hex(),
        "evm/bytecode/leanxmss_initcode.hex": initcode.hex(),
        "evm/bytecode/leanxmss.json": bytecode_manifest(runtime, initcode, main_eas, ctor_eas),
        "evm/src/ILeanXmss.sol": interface_solidity_source(),
        "evm/src/LeanXmss.sol": library_solidity_source(runtime),
        "evm/src/LeanXmssDeployer.sol": deployer_solidity_source(runtime, initcode),
        "evm/test/LeanXmss.t.sol": test_source(vectors, rejected, root_cmp_rejected),
    }
    return files, vectors


def artifacts():
    """Returns a mapping of repo-relative paths -> generated contents for all EVM artifacts."""
    return artifacts_and_vectors()[0]


def write():
    """Writes all generated EVM artifacts."""
    root = os.path.dirname(HERE)
    for rel, text in artifacts().items():
        full = os.path.join(root, rel)
        os.makedirs(os.path.dirname(full), exist_ok=True)
        open(full, "w").write(text)
        print("written:", rel)


# ---------------------------------------------------------------- gas measurement

GAS_SAMPLE = 1024       # signatures the gas is measured on: 8 keys of 128 leaf indices, each signed once
SAMPLE_TEST = """// SPDX-License-Identifier: MIT OR Apache-2.0
// Written and removed by evm/gen.py --measure: the gas of the verifier on the calls of cache/gas_sample.bin.
pragma solidity 0.8.39;

import {ILeanXmss} from "../src/ILeanXmss.sol";
import {LeanXmssDeployer} from "../src/LeanXmssDeployer.sol";

interface Vm {
    function readFileBinary(string calldata path) external view returns (bytes memory);
}

contract GasSampleTest {
    event log_named_uint(string key, uint256 val);

    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    ILeanXmss v;
    address emptyStop;

    function setUp() public {
        v = LeanXmssDeployer.deploy();
        emptyStop = deployStop();
    }

RUN
    function test_sample() public {
        bytes memory all = vm.readFileBinary("cache/gas_sample.bin");
        bytes memory cd = new bytes(SIZE);
        for (uint256 pos = 0; pos < all.length; pos += SIZE) {
            assembly {
                mcopy(add(cd, 32), add(add(all, 32), pos), SIZE)
            }
            (bool ok,) = run(cd);                      // warms both accounts
            require(ok, "a valid signature is rejected");
            uint256 used;
            (ok, used) = run(cd);
            require(ok);
            emit log_named_uint("sample: execution gas (call, warm)", used);
        }
    }

    function test_rejected() public {
        bytes memory all = vm.readFileBinary("cache/gas_rejected.bin");
        bytes memory cd = new bytes(SIZE);
        for (uint256 pos = 0; pos < all.length; pos += SIZE) {
            assembly {
                mcopy(add(cd, 32), add(add(all, 32), pos), SIZE)
            }
            run(cd);                                   // warms both accounts
            (bool ok, uint256 used) = run(cd);
            require(!ok, "a bad signature is accepted");
            emit log_named_uint("rejected: execution gas (call, warm)", used);
        }
    }
}
"""


def call(pk, m, sig):
    """The call verify(P, root, m0, m1, sig), ABI-encoded."""
    word = lambda x: x.ljust(32, bytes(1))
    return (SELECTOR + word(pk[:N]) + word(pk[N:])
            + m[:32] + word(m[32:]) + (SIG_AT - 36).to_bytes(32, "big")
            + len(sig).to_bytes(32, "big") + sig.ljust(-(-len(sig) // 32) * 32, bytes(1)))


def sample_calls(job):
    """The calls verify(P, root, m0, m1, sig) of the signatures at the leaf indices `indices` of the key of seed `seed`
    over first..last, ABI-encoded, and the digits of each."""
    seed, first, last, indices = job
    pk, sk = xmss.keygen_range(seed, first, last)
    out, digits = b"", []
    for e in indices:
        m = message(b"gas", e.to_bytes(4, "big"))
        sig = xmss.sign(sk, e, m)
        check(xmss.verify(pk, m, sig), f"sample signature at leaf {e} failed verification")
        out += call(pk, m, sig)
        digits.append(xmss.digits(pk[:N], pk[N:], e, m, sig[4:4 + N]))
    return out, digits


REJECTED_RANDOMIZERS = 2**16    # the randomizers searched for the least digit sum


def rejected_calls(seed):
    """Two calls the verifier rejects, of a valid signature at leaf index 500 of the key of seed `seed` over 0..1023:
    with its randomizer replaced by the one of the first REJECTED_RANDOMIZERS from R0 whose digits sum least (the
    verifier returns false after the digest), and with a bit of its first chain value flipped, which keeps its digits
    (the verifier runs to the end and returns false at the root). The calls, the least sum, and the digits of the
    second call."""
    e = 500
    pk, sk = xmss.keygen_range(seed, 0, 1023)
    S, P, prf, root = sk[:4]
    m = message(b"rejected", bytes(1))
    sig = xmss.sign(sk, e, m)
    R0 = int.from_bytes(xmss.keccak256(prf + P + xmss.FRAME + m + xmss.be32(e))[:N], "big")
    total = lambda R: sum(xmss.digits(P, root, e, m, R))
    least = min((((R0 + c) % 2**(8 * N)).to_bytes(N, "big") for c in range(REJECTED_RANDOMIZERS)), key=total)
    check(total(least) < T, "least randomizer did not fall below target sum")
    at_values = 4 + N                           # after the leaf index and the randomizer
    bad = [sig[:4] + least + sig[at_values:],
           sig[:at_values] + bytes([sig[at_values] ^ 1]) + sig[at_values + 1:]]
    check(not any(xmss.verify(pk, m, x) for x in bad), "rejected call unexpectedly verified")
    return b"".join(call(pk, m, x) for x in bad), total(least), xmss.digits(P, root, e, m, sig[4:at_values])


def measure_sample(forge, calldata):
    """The gas of the verifier on GAS_SAMPLE signatures, of 8 keys, each over 128 leaf indices spread over the tree,
    and on the calls of `rejected_calls`."""
    import multiprocessing
    per, chunk = GAS_SAMPLE // 8, 32
    jobs = []
    for k in range(8):
        first = k * 2**(H - 3) + 1000 * k
        last = first + per - 1
        jobs += [(bytes([32 + k]) * 32, first, last, range(at, at + chunk)) for at in range(first, last + 1, chunk)]
    with multiprocessing.Pool() as pool:
        rejected = pool.apply_async(rejected_calls, (bytes([40]) * 32,))
        parts = pool.map(sample_calls, jobs)
        bad, least_sum, at_root = rejected.get()
    sample = b"".join(p[0] for p in parts)
    digits = [x for p in parts for x in p[1]]
    check(len(sample) == GAS_SAMPLE * calldata and len(digits) == GAS_SAMPLE and len(bad) == 2 * calldata,
          "unexpected gas sample payload lengths")
    os.makedirs(os.path.join(HERE, "cache"), exist_ok=True)
    data, data_bad = os.path.join(HERE, "cache", "gas_sample.bin"), os.path.join(HERE, "cache", "gas_rejected.bin")
    test = os.path.join(HERE, "test", "GasSample.t.sol")
    try:
        open(data, "wb").write(sample)
        open(data_bad, "wb").write(bad)
        open(test, "w").write(SAMPLE_TEST.replace("RUN", RUN).replace("SIZE", str(calldata)))
        run = subprocess.run([forge, "test", "-vv", "--match-path", "test/GasSample.t.sol"], cwd=HERE, capture_output=True, text=True)
    finally:
        for path in (data, data_bad, test):
            if os.path.exists(path):
                os.remove(path)
    check(run.returncode == 0, run.stdout[-3000:] + run.stderr[-3000:])
    gas = [int(x) for x in re.findall(r"sample: execution gas \(call, warm\): (\d+)", run.stdout)]
    gas_bad = [int(x) for x in re.findall(r"rejected: execution gas \(call, warm\): (\d+)", run.stdout)]
    check(len(gas) == GAS_SAMPLE and len(gas_bad) == 2, f"unexpected gas log counts: {len(gas)}, {len(gas_bad)}")
    return gas, digits, gas_bad, least_sum, at_root


def features(x):
    """The terms of the gas model of a call whose digits are x: 1, then for each chain i and each digit k from 1 to
    W - 1, whether chain i's digit is k, but for the last chain's digit 1."""
    return [1] + [int(x[i] == k) for i in range(V) for k in range(1, W) if (i, k) != (V - 1, 1)]


def gas_model(digits, gas):
    """The gas of a call whose digits sum to T, fitted exactly on calls of digits `digits` and gas `gas`: base, plus
    cost[i][d] for each chain i of digit d."""
    n = len(features(digits[0]))
    basis = {}                                  # pivot column: a row with 1 there and 0 in the other pivots' columns
    for x, g in zip(digits, gas):
        check(sum(x) == T, f"sample digits sum to {sum(x)}, expected {T}")
        row = [Fraction(f) for f in features(x)] + [Fraction(g)]
        for p, b in basis.items():
            row = [a - row[p] * c for a, c in zip(row, b)]
        p = next((j for j in range(n) if row[j]), None)
        if p is not None:
            row = [a / row[p] for a in row]
            for q in basis:
                basis[q] = [a - basis[q][p] * c for a, c in zip(basis[q], row)]
            basis[p] = row
    check(len(basis) == n, f"the calls fix {len(basis)} of the {n} terms of the gas model")
    solution = [basis[j][n] for j in range(n)]
    check(all(s.denominator == 1 for s in solution), f"non-integer gas model solution: {solution}")
    base, rest = int(solution[0]), iter(int(s) for s in solution[1:])
    cost = [[0] + [0 if (i, k) == (V - 1, 1) else next(rest) for k in range(1, W)] for i in range(V)]
    for x, g in zip(digits, gas):
        check(predicted(base, cost, x) == g, f"gas model residual: predicted {predicted(base, cost, x)} != {g}")
    return base, cost


def predicted(base, cost, x):
    """The gas of a call of digits x by the model."""
    return base + sum(cost[i][d] for i, d in enumerate(x))


def gas_bound(base, cost):
    """The largest gas of the model over every V digits of W positions that sum to T, and digits that take it."""
    best = {0: (0, [])}                         # a sum of the digits so far: the most they cost, digits that do
    for i in range(V):
        step = {}
        for s, (g, x) in best.items():
            for d in range(W):
                if s + d <= T and (s + d not in step or g + cost[i][d] > step[s + d][0]):
                    step[s + d] = (g + cost[i][d], x + [d])
        best = step
    return base + best[T][0], best[T][1]


def gas_min_bound(base, cost):
    """The smallest gas of the model over every V digits of W positions that sum to T."""
    best = {0: 0}
    for i in range(V):
        step = {}
        for s, g in best.items():
            for d in range(W):
                if s + d <= T and (s + d not in step or g + cost[i][d] < step[s + d]):
                    step[s + d] = g + cost[i][d]
        best = step
    return base + best[T]


def expand_digit_costs(digit_costs):
    """Expands run-length encoded `digit_costs` from gas.json into a V x W integer table, checking contiguity."""
    check(isinstance(digit_costs, list) and bool(digit_costs), "digit_costs must be a non-empty list")
    cost = []
    expected = 0
    for entry in digit_costs:
        check(isinstance(entry, dict) and "chains" in entry and "costs" in entry, f"malformed digit_costs entry: {entry}")
        a, b = entry["chains"]
        c = entry["costs"]
        check(type(a) is int and type(b) is int and a == expected and b >= a, f"non-contiguous chains {entry['chains']}")
        check(isinstance(c, list) and len(c) == W and all(type(v) is int for v in c), f"bad costs {c}")
        cost.extend([c] * (b - a + 1))
        expected = b + 1
    check(expected == V and len(cost) == V, f"digit_costs covered {expected} chains, expected {V}")
    return cost


def runs(cost):
    """The costs of the chains, chains of equal costs in a row together: [first chain, last chain, costs]."""
    out = []
    for i, c in enumerate(cost):
        if out and out[-1][2] == c:
            out[-1][1] = i
        else:
            out.append([i, i, c])
    return out


def file_sha256(*path):
    return hashlib.sha256(open(os.path.join(HERE, *path), "rb").read()).hexdigest()


def foundry_config():
    """Reads pinned solc and evm_version from evm/foundry.toml."""
    text = open(os.path.join(HERE, "foundry.toml")).read()
    solc = re.search(r'^solc\s*=\s*"([^"]+)"', text, re.M)
    evm_ver = re.search(r'^evm_version\s*=\s*"([^"]+)"', text, re.M)
    check(solc is not None and evm_ver is not None, "missing solc or evm_version in evm/foundry.toml")
    return solc.group(1), evm_ver.group(1)


def _run_vector_tests(forge):
    """Runs `forge test -vv --match-path test/LeanXmss.t.sol` and returns `(forge_version, logs_by_label)`."""
    version = subprocess.run([forge, "--version"], capture_output=True, text=True, check=True).stdout.split("\n")[0].split()[-1]
    run = subprocess.run([forge, "test", "-vv", "--match-path", "test/LeanXmss.t.sol"], cwd=HERE, capture_output=True, text=True)
    check(run.returncode == 0, run.stdout[-3000:] + run.stderr[-3000:])
    logs = {}
    for key in ("signature bytes", "calldata bytes", "calldata zero bytes", "execution gas (call, warm)"):
        found = re.findall(r"(\w+): %s: (\d+)" % re.escape(key), run.stdout)
        logs[key] = {label: int(val) for label, val in found}
    return version, logs


VECTOR_LABELS = [
    "python_key0_0",
    "python_key0_1",
    "python_key1_2",
    "python_key1_3",
    "python_key2_4",
    "python_second_randomizer",
]


def check_vectors():
    """Runs Foundry vector tests and checks that live REVM gas/zero-byte logs and Forge version match evm/gas.json."""
    forge = os.environ.get("FORGE", "forge")
    version, logs = _run_vector_tests(forge)
    gas_doc = json.loads(open(os.path.join(HERE, "gas.json")).read())
    check(gas_doc["forge"] == version, f"forge version {version} != gas.json {gas_doc['forge']}")
    for key in ("signature bytes", "calldata bytes", "calldata zero bytes", "execution gas (call, warm)"):
        check(set(logs[key].keys()) == set(VECTOR_LABELS), f"missing/unexpected vector logs for {key}: {logs[key]}")
    check(set(logs["signature bytes"].values()) == {SIG}, f"unexpected signature bytes: {logs['signature bytes']}")
    check(set(logs["calldata bytes"].values()) == {scheme.CALLDATA}, f"unexpected calldata bytes: {logs['calldata bytes']}")
    live_gas = [logs["execution gas (call, warm)"][label] for label in VECTOR_LABELS]
    live_zeros = [logs["calldata zero bytes"][label] for label in VECTOR_LABELS]
    check(live_gas == gas_doc["execution_gas_of_each_vector"],
          f"live Foundry vector gas {live_gas} != gas.json {gas_doc['execution_gas_of_each_vector']}")
    check(live_zeros == gas_doc["calldata_zero_bytes_of_each_vector"],
          f"live Foundry calldata zero bytes {live_zeros} != gas.json {gas_doc['calldata_zero_bytes_of_each_vector']}")
    print("ok: live Foundry vector gas and calldata zero bytes match evm/gas.json:", live_gas)


def measure():
    """Runs the tests of the verifier and writes gas.json."""
    forge = os.environ.get("FORGE", "forge")
    version, logs = _run_vector_tests(forge)
    solc, evm_ver = foundry_config()
    check(evm_ver == EVM_VERSION, f"foundry.toml evm_version {evm_ver!r} != {EVM_VERSION!r}")
    for key in ("signature bytes", "calldata bytes", "calldata zero bytes", "execution gas (call, warm)"):
        check(set(logs[key].keys()) == set(VECTOR_LABELS), f"unexpected vector labels for {key}: {logs[key]}")
    check(set(logs["signature bytes"].values()) == {SIG} and set(logs["calldata bytes"].values()) == {scheme.CALLDATA},
          f"unexpected vector sizes: {logs}")
    gas = [logs["execution gas (call, warm)"][label] for label in VECTOR_LABELS]
    zeros = [logs["calldata zero bytes"][label] for label in VECTOR_LABELS]
    sample, digits, rejected, least_sum, at_root = measure_sample(forge, scheme.CALLDATA)
    base, cost = gas_model(digits, sample)
    bound, worst = gas_bound(base, cost)
    check(max(gas + sample + rejected) <= bound, f"observed gas {max(gas + sample + rejected)} > bound {bound}")
    check(rejected[1] == predicted(base, cost, at_root),
          f"at_the_root gas {rejected[1]} != predicted {predicted(base, cost, at_root)}")
    least, mean, largest = min(sample), round(sum(sample) / len(sample)), max(sample)
    runtime_bytes = len(bytes.fromhex(open(os.path.join(HERE, "bytecode", "leanxmss.hex")).read().strip()))
    initcode_bytes = len(bytes.fromhex(open(os.path.join(HERE, "bytecode", "leanxmss_initcode.hex")).read().strip()))
    out = dict(forge=version, solc=solc, geas=GEAS_VERSION, evm_version=EVM_VERSION, verifier="LeanXmss",
               n=N, height=H, wots=[V, W, T], signature_bytes=SIG, calldata_bytes=scheme.CALLDATA,
               runtime_bytes=runtime_bytes, initcode_bytes=initcode_bytes,
               hash_calls=scheme.VERIFY_CALLS, permutations=scheme.VERIFY, execution_gas=bound,
               execution_gas_model=dict(base=base, digit_costs=[dict(chains=[a, b], costs=c) for a, b, c in runs(cost)],
                                        worst_digits="".join(map(str, worst))),
               execution_gas_of_each_vector=gas,
               execution_gas_sample=dict(signatures=GAS_SAMPLE, least=least, mean=mean, largest=largest),
               execution_gas_rejected=dict(randomizers=REJECTED_RANDOMIZERS, least_digit_sum=least_sum,
                                           at_the_least_digit_sum=rejected[0], at_the_root=rejected[1]),
               main_eas_sha256=file_sha256("asm", "main.eas"),
               ctor_eas_sha256=file_sha256("asm", "ctor.eas"),
               runtime_hex_sha256=file_sha256("bytecode", "leanxmss.hex"),
               initcode_hex_sha256=file_sha256("bytecode", "leanxmss_initcode.hex"),
               manifest_sha256=file_sha256("bytecode", "leanxmss.json"),
               interface_sha256=file_sha256("src", "ILeanXmss.sol"),
               library_sha256=file_sha256("src", "LeanXmss.sol"),
               deployer_sha256=file_sha256("src", "LeanXmssDeployer.sol"),
               test_sha256=file_sha256("test", "LeanXmss.t.sol"),
               gen_py_sha256=file_sha256("gen.py"),
               foundry_toml_sha256=file_sha256("foundry.toml"),
               calldata_zero_bytes_of_each_vector=zeros)
    print(f"LeanXmss ({runtime_bytes} B runtime, {initcode_bytes} B initcode): at most {bound} gas for any input "
          f"(warm call; vectors {' '.join(map(str, gas))}; {GAS_SAMPLE} signatures: {least} to {largest}, mean {mean}; "
          f"rejected at digit sum {least_sum}: {rejected[0]}, at the root: {rejected[1]}), {SIG} bytes, "
          f"{scheme.VERIFY_CALLS} hash calls")
    open(os.path.join(HERE, "gas.json"), "w").write(json.dumps(out, indent=1) + "\n")


if __name__ == "__main__":
    if sys.argv[1:] == ["--measure"]:
        measure()
    elif sys.argv[1:] == ["--check-vectors"]:
        check_vectors()
    elif not sys.argv[1:]:
        write()
    else:
        print(__doc__)
