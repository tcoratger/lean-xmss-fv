module

public import LeanXmssFv.Spec
public import LeanXmssFv.Bytes
public import EthLib.Execution.Proofs.Evm.Instructions.Bitwise
public import EthLib.Execution.Evm.Instructions.Comparison
public import EthLib.Execution.Evm.Instructions.Arithmetic

/-!
# The checks of the decoder, as numbers

- On calldata below `2 ^ 64` bytes, each check of the code is one of the decoder's checks.
-/

@[expose] public section

namespace LeanXmssFv

open EthLib.Base (Fork U256)
open EthLib.Base.ByteOrder (ofBE ofBE_lt)
open EthLib.Execution.Evm
open leanXMSS

variable {fork : Fork} {message : Message fork}

/-! ## Words of the calldata -/

/-- The word that CALLDATALOAD reads is the number of the 32 bytes that `word` reads. -/
theorem toNat_loadWord (data : ByteArray) (s : Nat) :
    (loadWord data s 32).toNat = Spec.toNat (word data s) := by
  have h := ofBE_lt (bufferRead data s 32)
  rw [bufferRead_length] at h
  rw [loadWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using h), specToNat_eq_ofBE, word]

/-- The size of the calldata, as a word. -/
theorem toNat_size (hn : message.data.size < 2 ^ 64) :
    (BitVec.ofNat 256 message.data.size).toNat = message.data.size := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

/-- The selector of the calldata: the top 4 bytes of the first word. -/
theorem toNat_selector (data : ByteArray) :
    (bitwiseShr 224#256 (loadWord data 0 32)).toNat = Spec.toNat (bufferRead data 0 4) := by
  rw [toNat_bitwiseShr, show (224#256 : U256).toNat = 224 from rfl, toNat_loadWord, word,
    show (32 : Nat) = 4 + 28 from rfl, bufferRead_add, specToNat_eq_ofBE, specToNat_eq_ofBE,
    EthLib.Base.ByteOrder.ofBE_append, bufferRead_length]
  have h := ofBE_lt (bufferRead data (0 + 4) 28)
  rw [bufferRead_length] at h
  rw [show (256 : Nat) ^ 28 = 2 ^ 224 from rfl] at h ⊢
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h, Nat.zero_add]

/-! ## Zero bytes -/

/-- Bytes are all zero exactly when their number is zero. -/
theorem zeros_iff (l : List UInt8) : zeros l = true ↔ Spec.toNat l = 0 := by
  induction l using List.reverseRecOn with
  | nil => simp [zeros, Spec.toNat]
  | append_singleton l b ih =>
    rw [specToNat_eq_ofBE, EthLib.Base.ByteOrder.ofBE_append_singleton, ← specToNat_eq_ofBE]
    simp only [zeros, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, beq_iff_eq] at ih ⊢
    rw [ih]
    constructor
    · rintro ⟨h1, rfl⟩; simp [h1]
    · intro h
      refine ⟨by omega, ?_⟩
      apply UInt8.toNat_inj.mp
      simp only [UInt8.toNat_zero]
      omega

/-- The bytes of a word after the first `k` are zero exactly when `256 ^ (32 - k)` divides it. -/
theorem zeros_drop (w : U256) {k : Nat} (hk : k ≤ 32) :
    zeros ((wordBytes w).data.toList.drop k) = true ↔ w.toNat % 256 ^ (32 - k) = 0 := by
  rw [wordBytes_toList, show 32 = k + (32 - k) by omega, be_add,
    List.drop_left' (length_be _ _), zeros_iff, toNat_be, Nat.add_sub_cancel_left]

/-- The first `k` bytes of a word are zero exactly when it is below `256 ^ (32 - k)`. -/
theorem zeros_take (w : U256) {k : Nat} (hk : k ≤ 32) :
    zeros ((wordBytes w).data.toList.take k) = true ↔ w.toNat < 256 ^ (32 - k) := by
  rw [wordBytes_toList, show 32 = k + (32 - k) by omega, be_add,
    List.take_left' (length_be _ _), zeros_iff, toNat_be, Nat.add_sub_cancel_left]
  have hw := w.isLt
  have h2 : (2 : Nat) ^ 256 = 256 ^ (32 - k) * 256 ^ k := by
    rw [← Nat.pow_add, show (2 : Nat) ^ 256 = 256 ^ 32 from rfl]; congr 1; omega
  rw [h2] at hw
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hw), Nat.div_eq_zero_iff_lt (by positivity)]

/-- A word shifted left by `k` bits is zero exactly when its low `256 - k` bits are. -/
theorem shl_eq_zero_iff (x : Nat) {k : Nat} (hk : k ≤ 256) :
    x * 2 ^ k % 2 ^ 256 = 0 ↔ x % 2 ^ (256 - k) = 0 := by
  rw [show (2 : Nat) ^ 256 = 2 ^ (256 - k) * 2 ^ k by rw [← Nat.pow_add]; congr 1; omega,
    Nat.mul_mod_mul_right, Nat.mul_eq_zero]
  simp

/-- The first 20 bytes of a word are those of its high 160 bits. -/
theorem take20_wordBytes (w : U256) :
    (wordBytes w).data.toList.take 20 = Spec.be 20 (w.toNat / 2 ^ 96) := by
  rw [wordBytes_toList, show 32 = 20 + 12 from rfl, be_add, List.take_left' (length_be _ _)]
  rfl

/-! ## The checks -/

/-- A flag word is zero exactly when its condition fails. -/
theorem flag_eq_zero {c : Prop} [Decidable c] : ((if c then 1 else 0 : U256) = 0) ↔ ¬c := by
  by_cases h : c
  · rw [ite_eq_left h]; exact ⟨fun h1 => absurd h1 (by decide), fun hn => absurd h hn⟩
  · rw [ite_eq_right h]; exact ⟨fun _ => h, fun _ => rfl⟩

/-- A word is zero exactly when its number is. -/
theorem eq_zero_iff (w : U256) : w = 0 ↔ w.toNat = 0 :=
  ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq (by rw [h]; rfl)⟩

/-- XOR of two words is zero exactly when they are equal. -/
theorem xor_eq_zero (a b : U256) : bitwiseXor a b = 0 ↔ a.toNat = b.toNat := by
  rw [bitwiseXor, BitVec.toNat_inj]
  exact ⟨BitVec.xor_eq_zero_iff.mp, BitVec.xor_eq_zero_iff.mpr⟩

/-- The check of the size: the calldata holds the selector and the seven words of the head. -/
theorem checkSize (hn : message.data.size < 2 ^ 64) :
    greaterThan 228#256 (BitVec.ofNat 256 message.data.size) = 0 ↔
      4 + 7 * 32 ≤ message.data.size := by
  rw [greaterThan, flag_eq_zero, toNat_size hn, show (228#256 : U256).toNat = 228 from rfl]
  omega

/-- The check of the selector. -/
theorem checkSelector :
    bitwiseXor 2029900644#256 (bitwiseShr 224#256 (loadWord message.data 0 32)) = 0 ↔
      Spec.toNat (bufferRead message.data 0 4) = SELECTOR := by
  rw [xor_eq_zero, toNat_selector, SELECTOR, show (2029900644#256 : U256).toNat = 2029900644 from rfl,
    eq_comm]

/-- The check of the padding and of the offset of `sig`, in one word. -/
theorem checkHead (data : ByteArray) :
    bitwiseOr (bitwiseXor 192#256 (loadWord data 164 32))
        (bitwiseOr (bitwiseOr (bitwiseOr (bitwiseShl 160#256 (loadWord data 4 32))
          (bitwiseShl 160#256 (loadWord data 36 32))) (bitwiseShr 32#256 (loadWord data 68 32)))
          (bitwiseShl 64#256 (loadWord data 132 32))) = 0 ↔
      zeros ((word data 4).drop 20) ∧ zeros ((word data 36).drop 20) ∧
        zeros ((word data 68).take 28) ∧ zeros ((word data 132).drop 8) ∧
        Spec.toNat (word data 164) = 0xc0 := by
  simp only [word, ← wordBytes_loadWord_toList, zeros_drop _ (show 20 ≤ 32 by decide),
    zeros_drop _ (show 8 ≤ 32 by decide), zeros_take _ (show 28 ≤ 32 by decide),
    specToNat_eq_ofBE, ofBE_wordBytes, eq_zero_iff, toNat_bitwiseOr, toNat_bitwiseShl,
    toNat_bitwiseShr, Nat.or_eq_zero_iff, show (160#256 : U256).toNat = 160 from rfl,
    show (32#256 : U256).toNat = 32 from rfl, show (64#256 : U256).toNat = 64 from rfl,
    shl_eq_zero_iff _ (show 160 ≤ 256 by decide), shl_eq_zero_iff _ (show 64 ≤ 256 by decide),
    Nat.div_eq_zero_iff_lt (Nat.two_pow_pos 32)]
  rw [← eq_zero_iff, xor_eq_zero, show (192#256 : U256).toNat = 192 from rfl]
  simp only [Nat.reduceSub, Nat.reducePow]
  omega

/-- A word shifted right by 64 bits is zero exactly when it is below `2 ^ 64`. -/
theorem checkLength (w : U256) : bitwiseShr 64#256 w = 0 ↔ w.toNat < 2 ^ 64 := by
  rw [eq_zero_iff, toNat_bitwiseShr, show (64#256 : U256).toNat = 64 from rfl,
    Nat.div_eq_zero_iff_lt (by positivity)]

/-- The check that `sig` ends at or before the end of the calldata. -/
theorem checkEnd (hn : message.data.size < 2 ^ 64) {l : U256} (hl : l.toNat < 2 ^ 64) :
    lessThan (BitVec.ofNat 256 message.data.size) (add 228#256 l) = 0 ↔
      4 + 7 * 32 + l.toNat ≤ message.data.size := by
  have ha : (add 228#256 l).toNat = 228 + l.toNat := by
    rw [add, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [lessThan, flag_eq_zero, ha, toNat_size hn]
  omega

/-- The check of the length of `sig`: 2,260 bytes. -/
theorem checkSig (l : U256) : bitwiseXor 2260#256 l = 0 ↔ l.toNat = 2260 := by
  rw [xor_eq_zero, show (2260#256 : U256).toNat = 2260 from rfl, eq_comm]

end LeanXmssFv
