module

public import LeanXmssFv.Tree
public import LeanXmssFv.Dispatch

/-!
# The 32 levels of the Merkle path, and the root comparison

- The levels climb from the one-time public key to the root that the signature commits to.
- The code returns 1 when the 20 high bytes of that root are those of the root of the key.
-/

@[expose] public section

namespace LeanXmssFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (Answer)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- The index of the node at height `n` above the leaf `e`. -/
abbrev ecN (e n : Nat) : U256 := BitVec.ofNat 256 (e / 2 ^ n)

/-- The node at height `n` above the leaf `e`, from the one-time public key `leaf`. -/
def nodeW (data : ByteArray) (tw0 : U256) (e : Nat) (leaf : U256) : Nat → U256
  | 0 => leaf
  | n + 1 => levelHash data tw0 (BitVec.ofNat 256 (n + 1)) (ecN e n) (nodeW data tw0 e leaf n)

/-- Where the code is after `n` levels: at the next level, or after the loop. -/
def levelPc (n : Nat) : Nat := if n < 32 then 0x29b else 0x2d9

/-- **The first `n` levels** climb from the leaf to the node at height `n`. -/
theorem levels (hfork : .shapella ≤ fork) {e : Nat} (he : e < 2 ^ 32) {leaf tw0 : U256}
    {size : Nat} (hsize : 0x140 ≤ size) :
    ∀ n, n ≤ 32 → ∀ gas, 191 * n ≤ gas →
      Hoare fork (Known CODE message 0x29b [1#256, ecN e 0, leaf] size [(0, wordBytes tw0)] gas
          state substate returnData)
        (Known CODE message (levelPc n) [BitVec.ofNat 256 (n + 1), ecN e n,
          nodeW message.data tw0 e leaf n] size [(0, wordBytes tw0)] (gas - 191 * n) state substate
          returnData)
  | 0, _, _, _ => Triple.of_imp fun _ h => h
  | n + 1, hn, gas, hg => by
    have ih := levels (leaf := leaf) (tw0 := tw0) hfork he hsize n (by omega) gas (by omega)
    rw [show levelPc n = 0x29b by unfold levelPc; rw [ite_eq_left (by omega)]] at ih
    refine Triple.seq ih (Triple.seq (level hfork hsize (by omega)) ?_)
    have hlv : add 1#256 (BitVec.ofNat 256 (n + 1)) = BitVec.ofNat 256 (n + 1 + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp only [add, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hec : bitwiseShr 1#256 (ecN e n) = ecN e (n + 1) := by
      apply BitVec.eq_of_toNat_eq
      have h1 : e / 2 ^ n < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      have h2 : e / 2 ^ (n + 1) < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      rw [toNat_bitwiseShr, show (1#256 : U256).toNat = 1 from rfl]
      simp only [ecN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2,
        Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    have hgas : gas - 191 * n - 160 - 31 = gas - 191 * (n + 1) := by omega
    unfold levelPc
    split
    · next h =>
      refine (levelNext (by
        rw [hlv, Ne, xor_eq_zero]; simp only [BitVec.toNat_ofNat]; omega) (by omega)).consequence
        (fun _ h => h) fun _ h => ?_
      rw [hlv, hec, hgas] at h
      exact h
    · next h =>
      refine (levelLast (by
        rw [hlv, xor_eq_zero]; simp only [BitVec.toNat_ofNat]; omega) (by omega)).consequence
        (fun _ h => h) fun _ h => ?_
      rw [hlv, hec, hgas] at h
      exact h

/-- The word that the code returns: 1 when the 20 high bytes of the node and of the root agree. -/
abbrev rootWord (data : ByteArray) (nd : U256) : U256 :=
  isZero (bitwiseShr 96#256 (bitwiseXor (loadWord data 36 32) nd))

/-- From 0x2d9, the code compares the node with the root of the key and returns the verdict. -/
theorem finish (hfork : .shapella ≤ fork) {lv par nd : U256} {size gas : Nat}
    {facts : List (Nat × ByteArray)} (hsize : 0x140 ≤ size) (hgas : 32 ≤ gas) :
    Spec fork (Known CODE message 0x2d9 [lv, par, nd] size facts gas state substate returnData)
      (fun evm => Answer state (some (rootWord message.data nd)) evm ∧
        evm.substate = substate) := by
  iterate 12 sp_stepK
  exact (return_known (by sp_code) (by sp_code) List.mem_cons_self (by simp [size_wordBytes])
    ).consequence (fun _ h => h) fun _ h => answer_some_of_halted h

end LeanXmssFv
