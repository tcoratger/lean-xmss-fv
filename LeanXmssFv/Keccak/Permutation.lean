module

public import EthLib.Cryptography.Proofs.Hash.Keccak.Rounds
public import EthLib.Cryptography.Proofs.Hash.Keccak.Basic
public import Scheme.Keccak

/-!
# Keccak-f[1600] of EthLib is Keccak-f[1600] of lean-xmss

The two permutations agree once a state is read as its 25 lanes in order.
-/

@[expose] public section

namespace LeanXmssFv

open EthLib.Cryptography.Hash.Keccak
open leanXMSS

/-- The 25 lanes of an EthLib state, in index order. -/
def toVec (A : State) : Vector UInt64 25 :=
  #v[A.a0, A.a1, A.a2, A.a3, A.a4, A.a5, A.a6, A.a7, A.a8, A.a9, A.a10, A.a11, A.a12, A.a13,
    A.a14, A.a15, A.a16, A.a17, A.a18, A.a19, A.a20, A.a21, A.a22, A.a23, A.a24]


/-- The rotation of lean-xmss is EthLib's rotation, for every offset below 64. -/
theorem rot_eq_rotl (x : UInt64) (n : Nat) (h : n < 64) : Keccak.rot x n = rotl x n.toUInt64 := by
  unfold Keccak.rot rotl
  split
  · subst_vars
    rw [UInt64.shiftRight_eq_shiftRight_mod]
    simp
  · congr 2
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]
    simp
    omega

/-- The fold that builds ρ and π puts lane `keccakPi i` at each index: π as an explicit vector. -/
theorem piFold (f : ℕ → UInt64) :
    (List.range 25).foldl (fun b i => b.setIfInBounds (Keccak.keccakPi i) (f i))
      (Vector.replicate 25 0) =
    #v[f 0, f 6, f 12, f 18, f 24, f 3, f 9, f 10, f 16, f 22, f 1, f 7, f 13, f 19, f 20,
      f 4, f 5, f 11, f 17, f 23, f 2, f 8, f 14, f 15, f 21] := by
  apply Vector.ext
  intro i hi
  simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_append,
    List.foldl_cons, List.foldl_nil, Keccak.keccakPi]
  interval_cases i <;> simp

/-- Reading entry `i` of a vector built from a function. -/
theorem getD_ofFn {n : Nat} (g : Fin n → UInt64) (i : Nat) (h : i < n) :
    (Vector.ofFn g).toArray.getD i 0 = g ⟨i, h⟩ := by
  simp [Array.getD, h]

/-- Lane `i` of a state built from a function. -/
theorem lane_ofFn (g : Fin 25 → UInt64) (i : Nat) (h : i < 25) :
    Keccak.lane (Vector.ofFn g) i = g ⟨i, h⟩ :=
  getD_ofFn g i h

/-- Lane `i` of the lanes of a state is its lane `i`. -/
theorem lane_toVec (A : State) (i : Nat) : Keccak.lane (toVec A) i = A.getD i := by
  by_cases h : i < 25
  · interval_cases i <;> rfl
  · rw [State.getD_of_le A (by omega)]
    simp [Keccak.lane, toVec, Array.getD, h]

/-- The linear part of a round is θ, then ρ, then π, on the lanes. -/
theorem linear_toVec (A : State) : Keccak.linear (toVec A) = toVec (pi (rho (theta A))) := by
  unfold Keccak.linear
  rw [piFold]
  simp (disch := decide) only [lane_ofFn, getD_ofFn, Nat.reduceAdd, Nat.reduceMod,
    lane_toVec]
  simp (disch := decide) only [State.getD, rot_eq_rotl]
  simp only [toVec, pi, rho, theta, UInt64.xor_assoc]
  rfl

/-- χ, then the XOR of `rc` into lane 0, on the lanes. -/
theorem chi_iota_toVec (B : State) (rc : UInt64) :
    (let a : Vector UInt64 25 := Vector.ofFn fun i ↦
      Keccak.lane (toVec B) i ^^^
        (~~~ Keccak.lane (toVec B) (i.val - i.val % 5 + (i.val + 1) % 5) &&&
          Keccak.lane (toVec B) (i.val - i.val % 5 + (i.val + 2) % 5))
    a.setIfInBounds 0 (Keccak.lane a 0 ^^^ rc)) = toVec { chi B with a0 := (chi B).a0 ^^^ rc } := by
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_setIfInBounds, lane_ofFn _ 0 (by decide), Vector.getElem_ofFn]
  interval_cases i <;> simp only [lane_toVec, State.getD] <;> rfl

/-- One round of EthLib is one round of lean-xmss with the same round constant. -/
theorem round_toVec (ir : Fin ROUNDS) (A : State) :
    toVec (round ir A) = Keccak.round (toVec A) RC[ir] := by
  unfold Keccak.round
  rw [linear_toVec, chi_iota_toVec]
  rfl

/-- A run of rounds of EthLib is the fold of lean-xmss' round over their constants. -/
theorem foldl_round_toVec (l : List (Fin ROUNDS)) (A : State) :
    toVec (l.foldl (fun A ir => round ir A) A) =
      (l.map fun ir => RC[ir]).foldl Keccak.round (toVec A) := by
  induction l generalizing A with
  | nil => rfl
  | cons ir l ih => simp only [List.foldl_cons, List.map_cons, ih, round_toVec]

/-- The round constants of lean-xmss are EthLib's, in order. -/
theorem keccakRC_eq : Keccak.keccakRC = (List.finRange ROUNDS).map fun ir => RC[ir] := by
  decide

/-- Keccak-f[1600] of EthLib is Keccak-f[1600] of lean-xmss, on the lanes. -/
theorem keccakF_toVec (A : State) : toVec (keccakF A) = Keccak.keccakF1600 (toVec A) := by
  rw [keccakF_eq_rounds, rounds, Keccak.keccakF1600, keccakRC_eq, List.drop_zero,
    List.take_of_length_le (by simp), foldl_round_toVec]

end LeanXmssFv
