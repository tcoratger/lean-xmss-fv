module

public import LeanXmssFv.Spec
public import LeanXmssFv.Lists
public import EthLib.Base.Proofs.ByteOrder
public import EthLib.Base.Proofs.U256
public import EthLib.Execution.Proofs.Evm.Instructions.MemoryData

/-!
# Bytes of words, of numbers and of reads

- The scheme writes numbers as big-endian byte lists, and EthLib as byte arrays.
-/

@[expose] public section

namespace LeanXmssFv

open EthLib.Base (U256)
open EthLib.Base.ByteOrder (ofBE toBE)
open EthLib.Execution.Evm
open leanXMSS

/-! ## Numbers of bytes -/

/-- The scheme's number of bytes is EthLib's big-endian number. -/
theorem specToNat_eq_ofBE (bytes : List UInt8) : Spec.toNat bytes = ofBE bytes := by
  rw [EthLib.Base.ByteOrder.ofBE_eq_foldl]
  rfl

/-- EthLib's big-endian bytes of a number are the scheme's. -/
theorem toList_toBE_eq_be (n x : Nat) : (toBE n x).toList = Spec.be n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [show n + 1 = 1 + n by omega, EthLib.Base.ByteOrder.toList_toBE_add, ih]
    simp [Spec.be, List.range_succ, EthLib.Base.ByteOrder.toList_toBE_succ, Nat.add_comm 1 n]
    exact @UInt8.ofNat_mod_size (x / 256 ^ n)

/-- The scheme's big-endian bytes have the width they are written on. -/
theorem length_be (n x : Nat) : (Spec.be n x).length = n := by
  simp [Spec.be]

/-- Writing on `a + b` bytes writes the high part on `a` bytes, then the low part on `b`. -/
theorem be_add (a b x : Nat) : Spec.be (a + b) x = Spec.be a (x / 256 ^ b) ++ Spec.be b x := by
  rw [← toList_toBE_eq_be, EthLib.Base.ByteOrder.toList_toBE_add, toList_toBE_eq_be,
    toList_toBE_eq_be]

/-- `x` on `w` big-endian bytes reads back as `x` modulo `256 ^ w`. -/
theorem ofBE_be (w x : Nat) : ofBE (Spec.be w x) = x % 256 ^ w := by
  rw [← toList_toBE_eq_be, EthLib.Base.ByteOrder.ofBE_toBE]

/-- The number of bytes written on `w` bytes is the number modulo `256 ^ w`. -/
theorem toNat_be (w x : Nat) : Spec.toNat (Spec.be w x) = x % 256 ^ w := by
  rw [specToNat_eq_ofBE, ofBE_be]

/-- Bytes on `n` bytes depend only on the number modulo `256 ^ n`. -/
theorem be_mod (n x : Nat) : Spec.be n (x % 256 ^ n) = Spec.be n x := by
  rw [← toList_toBE_eq_be, ← toList_toBE_eq_be, EthLib.Base.ByteOrder.toBE_mod]

/-- Two numbers on `n` bytes are the same bytes exactly when they agree modulo `256 ^ n`. -/
theorem be_inj (n x y : Nat) : Spec.be n x = Spec.be n y ↔ x % 256 ^ n = y % 256 ^ n := by
  constructor
  · intro h
    rw [← toNat_be, ← toNat_be, h]
  · intro h
    rw [← be_mod n x, h, be_mod]

/-- Bytes on `a` bytes, then on `b` bytes, are the bytes of one number on `a + b` bytes. -/
theorem be_append (a b x y : Nat) :
    Spec.be a x ++ Spec.be b y = Spec.be (a + b) (x * 256 ^ b + y % 256 ^ b) := by
  rw [be_add]
  have hpos : 0 < 256 ^ b := by positivity
  have hlt : y % 256 ^ b < 256 ^ b := Nat.mod_lt _ hpos
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add,
    ← be_mod b (y % 256 ^ b + x * 256 ^ b), Nat.add_mul_mod_self_right, Nat.mod_mod, be_mod]

/-- The first `k` of `n` bytes are the bytes of the number without its `n - k` low bytes. -/
theorem take_be {n k : Nat} (x : Nat) (h : k ≤ n) :
    (Spec.be n x).take k = Spec.be k (x / 256 ^ (n - k)) := by
  rw [show n = k + (n - k) by omega, be_add, List.take_left' (length_be _ _),
    Nat.add_sub_cancel_left]

/-- The bytes after the first `k` of `n` bytes are the `n - k` low bytes. -/
theorem drop_be {n k : Nat} (x : Nat) (h : k ≤ n) :
    (Spec.be n x).drop k = Spec.be (n - k) x := by
  rw [show n = k + (n - k) by omega, be_add, List.drop_left' (length_be _ _),
    Nat.add_sub_cancel_left]

/-- The bytes of an OR are the ORs of the bytes. -/
theorem be_or (n x y : Nat) :
    Spec.be n (x ||| y) = List.zipWith (· ||| ·) (Spec.be n x) (Spec.be n y) := by
  unfold Spec.be
  rw [List.zipWith_map, List.zipWith_self]
  apply List.map_congr_left
  intro i _
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_or, Nat.toUInt8_eq, UInt8.toNat_ofNat']
  apply Nat.eq_of_testBit_eq
  intro j
  rw [show (256 : Nat) ^ i = 2 ^ (8 * i) by rw [Nat.pow_mul]]
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_or]
  cases decide (j < 8) <;> simp

/-! ## Bytes of words -/

/-- The bytes of a word are the scheme's big-endian bytes of its number. -/
theorem wordBytes_toList (w : U256) : (wordBytes w).data.toList = Spec.be 32 w.toNat := by
  simp only [wordBytes]
  rw [← toList_toBE_eq_be, ← EthLib.Base.U256.toList_toBeBytes]
  rfl

/-- The bytes of a word read back big-endian as the word. -/
theorem ofBE_wordBytes (w : U256) : ofBE (wordBytes w).data.toList = w.toNat := by
  rw [wordBytes_toList, ofBE_be]
  exact Nat.mod_eq_of_lt w.isLt

/-! ## Reads -/

/-- The bytes of a read of memory. -/
theorem toList_memoryReadBytes (b : ByteArray) (s n : Nat) :
    (memoryReadBytes b s n).data.toList = (b.data.toList.drop s).take n := by
  unfold memoryReadBytes
  split
  · subst_vars
    simp
  · simp [ByteArray.data_extract, Array.toList_extract, List.extract]

/-- The first bytes of a read are the read of fewer bytes. -/
theorem take_bufferRead (data : ByteArray) (o : Nat) {k n : Nat} (h : k ≤ n) :
    (bufferRead data o n).take k = bufferRead data o k := by
  rw [show n = k + (n - k) by omega, bufferRead_add, List.take_left' (bufferRead_length _ _ _)]

/-- The bytes of a read after the first ones are the read from further on. -/
theorem drop_bufferRead (data : ByteArray) (o : Nat) {k n : Nat} (h : k ≤ n) :
    (bufferRead data o n).drop k = bufferRead data (o + k) (n - k) := by
  rw [show n = k + (n - k) by omega, bufferRead_add, List.drop_left' (bufferRead_length _ _ _)]
  congr 1
  omega

/-- The bytes of the word that CALLDATALOAD reads are the 32 bytes it reads. -/
theorem wordBytes_loadWord_toList (data : ByteArray) (o : Nat) :
    (wordBytes (loadWord data o 32)).data.toList = bufferRead data o 32 := by
  have hlen : (bufferRead data o 32).length = 32 := bufferRead_length data o 32
  have h := EthLib.Base.ByteOrder.ofBE_lt (bufferRead data o 32)
  rw [hlen] at h
  rw [wordBytes_toList, ← toList_toBE_eq_be]
  simp only [loadWord, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by simpa using h)]
  exact EthLib.Base.ByteOrder.toList_toBE_ofBE_of_length hlen

/-- The `20 n` bytes from `q`, in chunks of 20, are the reads of 20 bytes from `q + 20 z`. -/
theorem chunks_bufferRead (data : ByteArray) (q n : Nat) :
    Spec.chunks (bufferRead data q (20 * n)) 20 =
      (List.range n).map fun z => bufferRead data (q + 20 * z) 20 := by
  rw [Spec.chunks, toChunks_mul 20 (by decide) n _ (by rw [bufferRead_length, Nat.mul_comm])]
  refine List.map_congr_left fun z hz => ?_
  rw [List.mem_range] at hz
  rw [drop_bufferRead _ _ (by omega), take_bufferRead _ _ (by omega), Nat.mul_comm z]

end LeanXmssFv
