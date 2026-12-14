module

public import LeanXmssFv.Keccak.Permutation
import EthLib.Base.Proofs.Bytes

/-!
# The sponge of EthLib is the sponge of lean-xmss

- Both absorb 136-byte blocks lane by lane, and pad with `0x01`, zeros and `0x80`.
- Both squeeze lanes 0 to 3, so the two Keccak-256 agree over Keccak-f[1600].
-/

@[expose] public section

namespace LeanXmssFv

open EthLib.Cryptography.Hash.Keccak
open EthLib.Base (byteAtOrZero byteAtOrZero_mk)
open leanXMSS

/-- The bytes of a concatenation are the concatenation of the bytes. -/
theorem mk_append (l l' : List UInt8) :
    (⟨(l ++ l').toArray⟩ : ByteArray) = ⟨l.toArray⟩ ++ ⟨l'.toArray⟩ := by
  ext1
  simp

/-- EthLib's lane at byte `8i` is lean-xmss' lane `i`, when the two read the same 8 bytes. -/
theorem laneAt_eq_littleEndianLane (b : ByteArray) (l : List UInt8) (i : Nat)
    (h : ∀ k < 8, byteAtOrZero b (8 * i + k) = l.getD (8 * i + k) 0) :
    Internal.laneAt b (8 * i) = Keccak.littleEndianLane l i := by
  unfold Internal.laneAt Keccak.littleEndianLane
  simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  rw [← Nat.add_zero (8 * i), h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
    h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]
  simp only [Nat.add_zero, Nat.mul_zero, UInt64.zero_or]
  rw [show (0 : Nat).toUInt64 = 0 from rfl, UInt64.shiftLeft_zero]
  rfl

/-- Below the rate, the padded message of fewer than 136 bytes is lean-xmss' last block. -/
theorem byteAtOrZero_pad_mk (data : List UInt8) (h : data.length < 136) (j : Nat)
    (hj : j < 136) :
    byteAtOrZero (pad RATE_256 ⟨data.toArray⟩) j =
      (Keccak.padBlock Keccak.padFirst data).getD j 0 := by
  have hs : (⟨data.toArray⟩ : ByteArray).size = data.length := by simp [ByteArray.size]
  unfold Keccak.padBlock
  simp only [List.getD_eq_getElem?_getD, List.getElem?_modify, List.getElem?_append,
    List.getElem?_replicate, Keccak.rate]
  by_cases hl : j < data.length
  · rw [byteAtOrZero_pad_of_lt _ (by rw [hs]; omega), byteAtOrZero_mk]
    simp [hl, List.getD_eq_getElem?_getD, show 135 ≠ j by omega, show data.length ≠ j by omega]
  · rw [byteAtOrZero_pad_of_le _ (by omega)]
    have hlt : j - data.length < 136 - data.length := by omega
    simp only [hs, RATE_256, Nat.mod_eq_of_lt h, hlt, hl, ite_true, ite_false, paddingByte,
      Keccak.padFirst, Keccak.padLast]
    split_ifs <;> first | omega | decide

/-- EthLib's XOR of a block is lean-xmss', when the 17 lanes of the rate agree. -/
theorem absorbBlock_toVec (S : State) (read : Nat → UInt64) (block : List UInt8)
    (h : ∀ i < 17, read (8 * i) = Keccak.littleEndianLane block i) :
    toVec (Internal.absorbBlock RATE_256 S read 0) = Vector.ofFn fun i =>
      if i.val < 17 then Keccak.lane (toVec S) i ^^^ Keccak.littleEndianLane block i
      else Keccak.lane (toVec S) i := by
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn, lane_toVec]
  interval_cases i <;>
    simp [Internal.absorbBlock, Internal.blockLane, RATE_256, toVec, State.getD, ← h]

/-- One block over Keccak-f[1600]: the XOR of the block, then the permutation. -/
theorem absorbBlocks_one (read : Nat → UInt64) (S : State) :
    Id.run (Internal.absorbBlocks (fun S => pure (keccakF S)) RATE_256 read 1 0 S) =
      keccakF (Internal.absorbBlock RATE_256 S read 0) :=
  rfl

/-- EthLib's absorbing of a padded message is lean-xmss', block by block. -/
-- The message has `n` whole blocks, and the last block holds its rest and the padding.
theorem absorb_toVec (n : Nat) : ∀ (data : List UInt8) (S : State), data.length / 136 = n →
    toVec (Id.run (Internal.absorbBlocks (fun S => pure (keccakF S)) RATE_256
      (Internal.laneAt (pad RATE_256 ⟨data.toArray⟩)) (n + 1) 0 S)) =
    Id.run (Keccak.absorbWith (fun s => pure (Keccak.keccakF1600 s)) Keccak.padFirst n (toVec S)
      data) := by
  induction n with
  | zero =>
    intro data S hn
    have hlen : data.length < 136 := by omega
    rw [absorbBlocks_one, Keccak.absorbWith, Keccak.absorbBlockWith, keccakF_toVec,
      absorbBlock_toVec S _ (Keccak.padBlock Keccak.padFirst data)]
    · rfl
    · intro i hi
      exact laneAt_eq_littleEndianLane _ _ _ fun k hk => byteAtOrZero_pad_mk data hlen _ (by omega)
  | succ n ih =>
    intro data S hn
    have hlen : 136 ≤ data.length := by omega
    have hsplit : (⟨data.toArray⟩ : ByteArray) =
        ⟨(data.take 136).toArray⟩ ++ ⟨(data.drop 136).toArray⟩ := by
      rw [← mk_append, List.take_append_drop]
    rw [hsplit, Nat.add_comm (n + 1) 1, absorbBlocks_pad_append _ lanes_rate _ _ 1 (n + 1)
      (by simp [ByteArray.size, RATE_256]; omega), Id.run_bind, absorbBlocks_one,
      ih _ _ (by simp; omega), Keccak.absorbWith, Id.run_bind, Keccak.absorbBlockWith,
      keccakF_toVec, absorbBlock_toVec S _ (data.take 136)]
    · rfl
    · intro i hi
      exact laneAt_eq_littleEndianLane _ _ _ fun k hk => byteAtOrZero_mk _ _

/-- The 32 bytes of EthLib's digest are the bytes of lanes 0 to 3, as lean-xmss writes them. -/
theorem squeeze256_toList (T : State) :
    (Internal.squeeze256 T).toList = Keccak.digestBytes
      #v[Keccak.lane (toVec T) 0, Keccak.lane (toVec T) 1, Keccak.lane (toVec T) 2,
        Keccak.lane (toVec T) 3] := by
  simp only [lane_toVec, State.getD]
  rfl

/-- The zero state has 25 zero lanes. -/
theorem toVec_zero : toVec State.zero = Vector.replicate 25 0 := by
  rfl

/-- EthLib's Keccak-256 and lean-xmss' Keccak-256 give the same 32 bytes. -/
theorem keccak256_toList (data : List UInt8) :
    (EthLib.Cryptography.Hash.Keccak.keccak256 ⟨data.toArray⟩).toList =
      Keccak.digestBytes (Keccak.keccak256 data) := by
  have hs : (⟨data.toArray⟩ : ByteArray).size = data.length := by simp [ByteArray.size]
  rw [keccak256_eq_squeeze256, spongeAbsorb_eq, squeeze256_toList, blockCount, hs,
    absorb_toVec (data.length / RATE_256) data State.zero rfl, toVec_zero]
  rfl

end LeanXmssFv
