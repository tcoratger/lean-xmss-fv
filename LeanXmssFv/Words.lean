module

public import LeanXmssFv.Path
public import LeanXmssFv.Digest

/-!
# The bytes that the code hashes are those that the scheme hashes

- Each word the code builds is a number, from `P`, the leaf index and constants.
- Its bytes are those of the scheme: `P`, then an address of FIPS 205, then the data.
-/

@[expose] public section

namespace LeanXmssFv

open EthLib.Base (U256)
open EthLib.Execution.Evm
open leanXMSS

/-! ## Numbers of words -/

/-- OR of a multiple of `2 ^ k` and a number below `2 ^ k` is their sum. -/
theorem or_eq_add {a b k : Nat} (ha : a % 2 ^ k = 0) (hb : b < 2 ^ k) : a ||| b = a + b := by
  have h : a = (a / 2 ^ k) <<< k := by
    rw [Nat.shiftLeft_eq]
    exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ha)).symm
  rw [h, ← Nat.shiftLeft_add_eq_or_of_lt hb]

/-- The number of a word below `2 ^ 256`. -/
theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 256) : (BitVec.ofNat 256 n : U256).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

variable {PW EW M1 : U256}

/-- Word 0 of the chain buffers: `P`, then the high 16 bits of the leaf index. -/
theorem toNat_chainW0 (hP : PW.toNat % 2 ^ 96 = 0) (he : EW.toNat < 2 ^ 32) :
    (chainW0 PW EW).toNat = PW.toNat + EW.toNat / 2 ^ 16 := by
  rw [toNat_bitwiseOr, toNat_bitwiseShr, show (16#256 : U256).toNat = 16 from rfl]
  exact or_eq_add (k := 96) hP (by omega)

/-- The low 16 bits of the leaf index, in the 2 high bytes. -/
theorem toNat_eLo (EW : U256) : (eLo EW).toNat = EW.toNat % 2 ^ 16 * 2 ^ 240 := by
  rw [toNat_bitwiseShl, show (240#256 : U256).toNat = 240 from rfl]
  rw [show (2 : Nat) ^ 256 = 2 ^ 16 * 2 ^ 240 from rfl, Nat.mul_mod_mul_right]

/-- Word 1 of the buffer of position `k`. -/
theorem toNat_posWord {k : Nat} (hk : k < 3) (EW : U256) :
    (posWord k EW).toNat = k * 2 ^ 176 + EW.toNat % 2 ^ 16 * 2 ^ 240 := by
  rw [toNat_bitwiseOr, toNat_eLo, toNat_ofNat_lt (by omega), Nat.or_comm,
    or_eq_add (k := 240) (by omega) (by omega), Nat.add_comm]

/-- Word 0 of the input of the one-time key: `P`, the type 1, the high 16 bits of the index. -/
theorem toNat_leafW0 (hP : PW.toNat % 2 ^ 96 = 0) (he : EW.toNat < 2 ^ 32) :
    (bitwiseOr 65536#256 (chainW0 PW EW)).toNat = PW.toNat + 2 ^ 16 + EW.toNat / 2 ^ 16 := by
  rw [toNat_bitwiseOr, toNat_bitwiseOr, toNat_bitwiseShr, show (16#256 : U256).toNat = 16 from rfl,
    show (65536#256 : U256).toNat = 2 ^ 16 from rfl, ← Nat.or_assoc, Nat.or_comm (2 ^ 16),
    Nat.or_assoc, or_eq_add (k := 16) (a := 2 ^ 16) (by decide) (by omega),
    or_eq_add (k := 96) hP (by omega), Nat.add_assoc]

/-- Word 0 of the hashes of the tree: `P`, then the type 2. -/
theorem toNat_treeW0 (hP : PW.toNat % 2 ^ 96 = 0) :
    (bitwiseOr 131072#256 PW).toNat = PW.toNat + 2 ^ 17 := by
  rw [toNat_bitwiseOr, show (131072#256 : U256).toNat = 2 ^ 17 from rfl, Nat.or_comm,
    or_eq_add (k := 96) hP (by decide)]

/-- Word 1 of the hash of level `lv`: the level, then the index of the parent. -/
theorem toNat_treeW1 {lv ec : U256} (hlv : lv.toNat < 2 ^ 32) (hec : ec.toNat < 2 ^ 33) :
    (treeW1 lv ec).toNat = lv.toNat * 2 ^ 208 + ec.toNat / 2 * 2 ^ 176 := by
  rw [toNat_bitwiseOr, toNat_bitwiseShl, toNat_bitwiseShl, toNat_bitwiseShr,
    show (208#256 : U256).toNat = 208 from rfl, show (176#256 : U256).toNat = 176 from rfl,
    show (1#256 : U256).toNat = 1 from rfl, Nat.pow_one, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  exact or_eq_add (k := 208) (by simp [Nat.mul_mod_left]) (by omega)

/-- The word stored at 0x70: `m1`, then the leaf index in bytes 8 to 11. -/
theorem toNat_msgW (hm : M1.toNat % 2 ^ 192 = 0) (he : EW.toNat < 2 ^ 32) :
    (bitwiseOr (bitwiseShl 160#256 EW) M1).toNat = M1.toNat + EW.toNat * 2 ^ 160 := by
  rw [toNat_bitwiseOr, toNat_bitwiseShl, show (160#256 : U256).toNat = 160 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.or_comm]
  exact or_eq_add (k := 192) hm (by omega)

/-! ## Bytes of the hash inputs -/

/-- One byte below 256 is its number on one byte. -/
theorem be_one {i : Nat} (hi : i < 256) :
    [UInt8.ofNat (BitVec.ofNat 256 i : U256).toNat] = Spec.be 1 i := by
  rw [toNat_ofNat_lt (by omega)]
  simp [Spec.be]

/-- The input of a hash of a chain: `P`, the address of the chain at position `k`, the value. -/
theorem chainInput_toList (hP : PW.toNat % 2 ^ 96 = 0) (he : EW.toNat < 2 ^ 32) {k i : Nat}
    (hk : k < 3) (hi : i < 256) (v : U256) :
    (headBytes (chainW0 PW EW) (posWord k EW) ++
        (⟨#[UInt8.ofNat (BitVec.ofNat 256 i : U256).toNat]⟩ ++
          (tailBytes (posWord k EW) ++ memoryReadBytes (wordBytes v) 0 20))).data.toList =
      (wordBytes PW).data.toList.take 20 ++ Spec.adrs Spec.CHAIN EW.toNat i k ++
        (wordBytes v).data.toList.take 20 := by
  simp only [headBytes, tailBytes, ByteArray.data_append, Array.toList_append,
    toList_memoryReadBytes, List.drop_zero, wordBytes_toList]
  rw [be_one hi,
    take_be _ (by omega), take_be _ (by omega), take_be _ (by omega), drop_be _ (by omega),
    take_be _ (by omega)]
  simp only [Spec.adrs, Spec.CHAIN, be_append, Nat.reduceAdd, Nat.reduceSub]
  rw [be_inj, toNat_chainW0 hP he, toNat_posWord hk]
  omega

/-- The first 42 bytes of the input of the one-time key: `P`, then the address of the key. -/
theorem leafInput_toList (hP : PW.toNat % 2 ^ 96 = 0) (he : EW.toNat < 2 ^ 32) :
    (wordBytes (bitwiseOr 65536#256 (chainW0 PW EW)) ++
        memoryReadBytes (wordBytes (eLo EW)) 0 10).data.toList =
      (wordBytes PW).data.toList.take 20 ++ Spec.adrs Spec.WOTS_PK EW.toNat := by
  simp only [ByteArray.data_append, Array.toList_append, toList_memoryReadBytes, List.drop_zero,
    wordBytes_toList]
  rw [take_be _ (by omega), take_be _ (by omega)]
  simp only [Spec.adrs, Spec.WOTS_PK, be_append, Nat.reduceAdd, Nat.reduceSub]
  rw [be_inj, toNat_leafW0 hP he, toNat_eLo]
  omega

/-- The first 42 bytes of a hash of the tree: `P`, then the address of the parent node. -/
theorem treeInput_toList (hP : PW.toNat % 2 ^ 96 = 0) {lv ec : U256} (hlv : lv.toNat < 2 ^ 32)
    (hec : ec.toNat < 2 ^ 33) :
    (wordBytes (bitwiseOr 131072#256 PW) ++
        memoryReadBytes (wordBytes (treeW1 lv ec)) 0 10).data.toList =
      (wordBytes PW).data.toList.take 20 ++ Spec.adrs Spec.TREE 0 lv.toNat (ec.toNat / 2) := by
  simp only [ByteArray.data_append, Array.toList_append, toList_memoryReadBytes, List.drop_zero,
    wordBytes_toList]
  rw [take_be _ (by omega), take_be _ (by omega)]
  simp only [Spec.adrs, Spec.TREE, be_append, Nat.reduceAdd, Nat.reduceSub]
  rw [be_inj, toNat_treeW0 hP, toNat_treeW1 hlv hec]
  omega

/-- The 20 bytes that the code writes from 0x3c: the frame of the context. -/
theorem frame_bytes : (memoryReadBytes (wordBytes FRAMEW) 0 20).data.toList = Spec.FRAME := by
  decide +kernel

/-- The input of the digest: `R`, `P`, the root, the frame, the message and the leaf index. -/
theorem preimage_toList {R ROOT M0 : U256} (hm : M1.toNat % 2 ^ 192 = 0)
    (he : EW.toNat < 2 ^ 32) :
    (preimage R PW ROOT M0 (bitwiseOr (bitwiseShl 160#256 EW) M1)).data.toList =
      (wordBytes R).data.toList.take 20 ++ (wordBytes PW).data.toList.take 20 ++
        (wordBytes ROOT).data.toList.take 20 ++ Spec.FRAME ++
        ((wordBytes M0).data.toList ++ (wordBytes M1).data.toList.take 8) ++
        Spec.be 4 EW.toNat := by
  rw [← frame_bytes]
  simp only [preimage, ByteArray.data_append, Array.toList_append, toList_memoryReadBytes,
    List.drop_zero, List.append_assoc]
  congr 5
  simp only [wordBytes_toList]
  rw [take_be _ (by omega), take_be _ (by omega), be_append, be_inj, toNat_msgW hm he]
  omega

end LeanXmssFv
