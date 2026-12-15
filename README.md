# lean-xmss-fv

This repository proves in Lean 4 that the EVM verifier of leanXMSS answers exactly what the scheme accepts.
The verifier is `evm/asm/main.eas` of [ethereum/lean-xmss](https://github.com/ethereum/lean-xmss), a program written by hand in [geas](https://github.com/fjl/geas).
The proof is about its runtime bytecode, the 761 bytes that geas v0.3.3 assembles, so the assembler is not trusted.

## The theorem

The main theorem is `answers`, in `LeanXmssFv/Main.lean`.
Its hypotheses are:

- the fork is Shanghai or a later one, with EthLib's one gas counter (from Glamsterdam, not the state gas meter of EIP-8037);
- the calldata is shorter than `2 ^ 64` bytes;
- the call has at least 19,883 gas.

The code targets Prague, but its newest opcode is `PUSH0`, so it runs the same from Shanghai on.
The caller, the value, the calldata, the static flag and the state are all free.
From the first byte of the code, the call then stops, and:

- it returns the ABI word 1 when the call carries no value, the calldata decodes as `verify(bytes20,bytes20,uint32,bytes32,bytes8,bytes)`, and the scheme accepts the signature;
- it returns the ABI word 0 for every other call that decodes and carries no value;
- it reverts with no output otherwise.

In every case, the state it ends with reads as the state it started from, and the substate is kept, so the call writes no log.

The decoding of the calldata is the one that the code makes: `decode` in `LeanXmssFv/Spec.lean` states each of its checks.

- The calldata holds the selector `0x78fdd364` and the seven words of the head, 228 bytes.
- The 12 low bytes of the words of the root and of `P` are zero.
- The 28 high bytes of the word of the leaf index are zero.
- The 24 low bytes of the word of `m1` are zero.
- The offset word of the signature is `0xc0`.
- The length word of the signature is below `2 ^ 64`, and the signature ends inside the calldata.

A signature of another length than 2,260 bytes decodes, and the scheme rejects it.
Bytes after the signature are not read, so both the padded calls of 2,500 bytes and the calls of 2,488 bytes decode.

The scheme is `Spec.verify` of lean-xmss, on the key `root ‖ P`, the leaf index, the message `m0 ‖ m1[0..8]` and the signature.
The permutation of its model is answered by its own Keccak-f[1600].

## The gas

19,883 gas suffice for every input.
They count only the gas that the code of the verifier uses.

- Digits of the digest that do not sum to 160 return 0 before the chains.
- A chain costs 287, 224, 138 or 53 gas at the digits 0 to 3.
- The 80 chains of digits that sum to 160 cost at most 11,080 gas: forty digits 1 and forty digits 3.
- The other segments of the code cost the same gas on every path that reaches them.

Upstream gives 19,983 gas for a warm call: this bound and 100 for the warm `STATICCALL`.
Its tests subtract a call to a contract of one `STOP`, so the opcodes of the test contract do not enter the number.
Upstream also gives 20,298 and 22,798 gas before a warm and a cold call.
`LeanXmssFv/Main.lean` proves that these are the least amounts that forward the bound under the rule of EIP-150.

The gas is EthLib's one counter.
From Glamsterdam, the theorem says nothing about the state gas meter of EIP-8037.

## Where each part comes from

The proof takes each of its two parts from one source.

- The EVM comes from [EthLib](https://github.com/ethereum/EthLib): the semantics of every opcode and its gas, and the program logic that steps through a bytecode.
- The cryptography comes from lean-xmss (`formal/`): the scheme in `Scheme/Spec.lean` and its Keccak-256 in `Scheme/Keccak.lean`.

Nothing about leanXMSS goes into EthLib, and the repository does not restate the scheme.
It repeats two things from lean-xmss, because no library of it exports them without its whole proof stack: three lemmas on `List.toChunks`, and the oracles with which lean-xmss runs its test vectors.

The two sources meet once.
The `KECCAK256` opcode hashes with EthLib's Keccak-256, and the scheme with the Keccak-256 of lean-xmss.
The theorem `keccak256_eq` proves that the two give the same 32 bytes on every input:

- the two permutations are equal on every state, round by round (`LeanXmssFv/Keccak/Permutation.lean`);
- the two sponges pad alike, absorb the same blocks of 136 bytes, and squeeze the same four lanes (`LeanXmssFv/Keccak/Sponge.lean`).

## How the proof is laid out

- `LeanXmssFv/Steps.lean`, `Grown.lean`, `Bytes.lean`, `Run.lean`, `Lists.lean` and `Swar.lean`: the step tactics, and the lemmas on bytes, runs, lists and packed digits;
- `LeanXmssFv/Decode.lean` and `Dispatch.lean`: the checks of the calldata, as numbers, and the dispatcher;
- `LeanXmssFv/Digest.lean`: the digest, the sum of its digits and the setup of the chain buffers;
- `LeanXmssFv/Chain.lean` and `Lanes.lean`: one hash of a chain, and each chain of a pass at each digit;
- `LeanXmssFv/Pass.lean` and `Chains.lean`: the 20 passes over memory that grows, and the bound on their gas;
- `LeanXmssFv/Tree.lean` and `Path.lean`: the one-time public key, the 32 levels of the path and the answer;
- `LeanXmssFv/Words.lean` and `Verify.lean`: the bytes that the code hashes, and the verdict of `Spec.verify` in the order of the code;
- `LeanXmssFv/Body.lean` and `Main.lean`: the body, the bound and the main theorem.

`LeanXmssFv/Code.lean` is written by `tools/generate-code.py` from `evm/bytecode/leanxmss.hex`.
The script fails if the hex does not have the size and the SHA-256 that `evm/bytecode/leanxmss.json` gives.
CI assembles `evm/asm/main.eas` with geas v0.3.3, and fails if the result is not the hex, or if the script writes a different file.

`Checks/Axioms.lean` fails the build if `answers` or `keccak256_eq` rests on anything but Lean's three standard axioms: `propext`, `Classical.choice` and `Quot.sound`.

## Versions

- lean-xmss at `58a2b8647`; `evm/` and `scripts/scheme.py` are copies of its files at that commit.
- EthLib at `9628260d5`.
- Lean `v4.36.0`, Mathlib `fc4f59e57`, VCVio `f1e63c78` (the version that lean-xmss pins; the EVM proofs do not import VCVio).
- geas v0.3.3: the runtime code has SHA-256 `92b31d9801a40fffcd20cf7925d99cba341fa289c098895e53491f536e614b6b`.

## Build

```sh
go install github.com/fjl/geas/cmd/geas@v0.3.3
geas -a -no-nl evm/asm/main.eas | cmp - <(tr -d '\n' < evm/bytecode/leanxmss.hex)
python3 tools/generate-code.py --check
lake exe cache get
lake build --wfail LeanXmssFv Checks
```
