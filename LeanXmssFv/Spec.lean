module

public import EthLib.Execution.Evm.Machine.Memory
public import Scheme.Spec

/-!
# What a call of the verifier must answer

- The code decodes the calldata of `verify(bytes20,bytes20,uint32,bytes32,bytes8,bytes)` its own way.
- It takes only the canonical head, with the offset `0xc0`, and ignores bytes after `sig`.
- A call that decodes and carries no value returns whether the scheme accepts them.
- The scheme is leanXMSS (lean-xmss, `Scheme/Spec.lean`) over Keccak-f[1600].
-/

@[expose] public section

namespace LeanXmssFv

open OracleComp OracleSpec
open leanXMSS leanXMSS.Model
open EthLib.Execution.Evm (bufferRead)

/-! ## leanXMSS over Keccak-f[1600] -/

/-- The oracles of the model, answered by Keccak-f[1600]. -/
def keccakF : QueryImpl RandomPermutationOracles Id
  -- lean-xmss runs its test vectors with the same oracles (`Tests/Spec.lean`).
  --
  -- The verifier asks for no coin, so this answer is never read.
  | .inl n => (0 : Fin (n + 1))
  -- A forward query of the permutation gets Keccak-f[1600] of its state.
  | .inr (.forward x) => Keccak.keccakF1600 x
  -- The verifier makes no inverse query, so this answer is never read.
  | .inr (.inverse y) => y

/-- A computation of the scheme, run over Keccak-f[1600]. -/
def run {α : Type} (x : Spec.Perm α) : α :=
  Id.run (simulateQ keccakF x)

/-! ## The calldata -/

/-- The selector of `verify(bytes20,bytes20,uint32,bytes32,bytes8,bytes)`. -/
def SELECTOR : Nat := 0x78fdd364

/-- The 32 bytes of the calldata from byte `start`, as CALLDATALOAD reads them. -/
def word (data : ByteArray) (start : Nat) : List UInt8 :=
  -- Bytes past the end of the calldata read as zero.
  bufferRead data start 32

/-- Whether bytes are all zero. -/
def zeros (bytes : List UInt8) : Bool :=
  bytes.all (· == 0)

/-- The arguments of a call, as the scheme takes them. -/
structure Call where
  /-- The root of the key: the 20 high bytes of its word. -/
  root : List UInt8
  /-- The public parameter `P` of the key: the 20 high bytes of its word. -/
  P : List UInt8
  /-- The leaf index: the number of its word. -/
  e : Nat
  /-- The 40 bytes of the message: the word of `m0`, then the 8 high bytes of the word of `m1`. -/
  m : List UInt8
  /-- The bytes of the signature. -/
  sig : List UInt8

/-- The arguments of the calldata, or nothing when the code reverts on it. -/
def decode (data : ByteArray) : Option Call :=
  -- The checks are those of the code, which reverts when one fails.
  --
  -- The check of the value is apart, in the answer of a call.
  --
  -- The head: the selector, then seven words, the last the length of `sig`.
  if 4 + 7 * 32 ≤ data.size ∧ Spec.toNat (bufferRead data 0 4) = SELECTOR ∧
      -- The 12 low bytes of the words of the root and of `P` are zero.
      zeros ((word data 4).drop 20) ∧ zeros ((word data 36).drop 20) ∧
      -- The 28 high bytes of the word of the leaf index are zero.
      zeros ((word data 68).take 28) ∧
      -- The 24 low bytes of the word of `m1` are zero.
      zeros ((word data 132).drop 8) ∧
      -- The bytes of `sig` start right after the head: the offset word is 0xc0.
      Spec.toNat (word data 164) = 0xc0 then
    -- The length word of `sig`.
    let length := Spec.toNat (word data 196)
    -- The length is below `2 ^ 64`, and `sig` ends at or before the end of the calldata.
    if length < 2 ^ 64 ∧ 4 + 7 * 32 + length ≤ data.size then
      -- Bytes after `sig` are not read.
      some ⟨(word data 4).take 20, (word data 36).take 20, Spec.toNat (word data 68),
        word data 100 ++ (word data 132).take 8, bufferRead data (4 + 7 * 32) length⟩
    else none
  else none

/-! ## The answer -/

/-- Whether leanXMSS accepts the signature of the call.

The key is `root ‖ P`, as the scheme lays it out. -/
def accepts (call : Call) : Bool :=
  run (Spec.verify (call.root ++ call.P) call.e call.m call.sig)

end LeanXmssFv
