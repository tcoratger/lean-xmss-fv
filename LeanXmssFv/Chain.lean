module

public import LeanXmssFv.Steps
public import LeanXmssFv.Decode

/-!
# One chain

- A pass of the code runs four chains, one for each digit of a byte of the digest.
- A chain hashes its value as many times as its digit is below 3, then leaves the value.
- Each hash reads one of three buffers, which hold `P`, the leaf index and the position.
-/

@[expose] public section

namespace LeanXmssFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray} {gas : Nat}

/-! ## The words of the buffers -/

/-- Word 0 of the chain buffers: `P`, then the high 16 bits of the leaf index. -/
abbrev chainW0 (P e : U256) : U256 := bitwiseOr P (bitwiseShr 16#256 e)

/-- The low 16 bits of the leaf index, in the high 2 bytes of a word. -/
abbrev eLo (e : U256) : U256 := bitwiseShl 240#256 e

/-- Word 1 of the buffer of position `k`: the low bits of the leaf index, then `k` in byte 9. -/
abbrev posWord (k : Nat) (e : U256) : U256 := bitwiseOr (BitVec.ofNat 256 (k * 2 ^ 176)) (eLo e)

/-- The first 37 bytes of a buffer: word 0, then 5 bytes of word 1. -/
abbrev headBytes (w0 w1 : U256) : ByteArray := wordBytes w0 ++ memoryReadBytes (wordBytes w1) 0 5

/-- The 4 bytes of a buffer after the chain index: the position, in its last byte. -/
abbrev tailBytes (w1 : U256) : ByteArray := memoryReadBytes (wordBytes w1) 6 4

/-- One hash of a chain on the bytes `Q` and `R` of a buffer: `Q`, the index, `R`, the value. -/
def stepHash (Q R : ByteArray) (i v : U256) : U256 :=
  keccak (Q ++ (⟨#[UInt8.ofNat i.toNat]⟩ ++ (R ++ memoryReadBytes (wordBytes v) 0 20)))

/-- One hash of a chain in the buffer whose word 1 is `w1`. -/
abbrev stepWord (w0 w1 i v : U256) : U256 := stepHash (headBytes w0 w1) (tailBytes w1) i v

/-- The end of chain `i` from the value `v` at the digit `d`: a hash for each position from `d`. -/
def chainWord (w0 e i v : U256) : Nat → U256
  | 0 => stepWord w0 (posWord 2 e) i (stepWord w0 (posWord 1 e) i (stepWord w0 (posWord 0 e) i v))
  | 1 => stepWord w0 (posWord 2 e) i (stepWord w0 (posWord 1 e) i v)
  | 2 => stepWord w0 (posWord 2 e) i v
  | _ => v

/-- The facts of memory during the chains.

- The three buffers of positions 0, 1 and 2, at 0xa0, 0x50 and 0, without their index byte.
- The input of the one-time key: its 42 first bytes from 0xf0, then the chain ends from 0x11a. -/
abbrev chainFacts (w0 e : U256) (L E : ByteArray) : List (Nat × ByteArray) :=
  [(0x11a, E), (0xf0, L), (0xa0, headBytes w0 (posWord 0 e)), (0xc6, tailBytes (posWord 0 e)),
    (0x50, headBytes w0 (posWord 1 e)), (0x76, tailBytes (posWord 1 e)),
    (0, headBytes w0 (posWord 2 e)), (0x26, tailBytes (posWord 2 e))]

/-! ## One hash -/

/-- The buffer of position `k`: at 0xa0, 0x50 and 0 for the positions 0, 1 and 2. -/
def bufferAt : Nat → Nat
  | 0 => 0xa0
  | 1 => 0x50
  | _ => 0

/-- The first bytes of the hashes of position `k`, in the four chains of a pass. -/
def stepPcs : Nat → List Nat
  | 0 => [0x163, 0x1af, 0x1fc, 0x249]
  | 1 => [0x170, 0x1bc, 0x209, 0x256]
  | _ => [0x17d, 0x1c9, 0x216, 0x263]

/-- The number of bytes of a hash of position `k`. -/
def stepLen : Nat → Nat
  | 2 => 11
  | _ => 12

/-- The gas of a hash of position `k`. -/
def stepGas : Nat → Nat
  | 2 => 62
  | _ => 63

/-- The 62 bytes that a hash of position `k` reads, along its facts. -/
theorem readFacts_step {k : Nat} (hk : k < 3) {B v Q R : ByteArray} {F : List (Nat × ByteArray)}
    (hB : B.size = 1) (hv : v.size = 32) (hQ : Q.size = 37) (hR : R.size = 4) :
    readFacts ((bufferAt k + 0x25, B) :: (bufferAt k + 0x2a, v) :: (bufferAt k, Q) ::
        (bufferAt k + 0x26, R) :: F) (bufferAt k) 62 =
      some (Q ++ (B ++ (R ++ memoryReadBytes v 0 20))) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
  simp only [bufferAt, Nat.reduceAdd] <;>
  sp_read [hB, hv, hQ, hR]

/-- One hash of position 0, at 0xa0, which keeps the facts. -/
theorem hashStep0 {pc : Nat} (hpc : pc ∈ stepPcs 0)
    {v i : U256} {rest : List U256} {size : Nat} {Q R : ByteArray} {F : List (Nat × ByteArray)}
    (hQ : Q.size = 37) (hR : R.size = 4) (hsize : 0x140 ≤ size) (hrest : rest.length ≤ 16)
    (hF1 : ∀ f ∈ F, Apart 0xc5 1 f = true) (hF2 : ∀ f ∈ F, Apart 0xca 32 f = true)
    (hgas : 63 ≤ gas) :
    Hoare fork (Known CODE message pc (v :: i :: rest) size ((0xa0, Q) :: (0xa0 + 0x26, R) :: F) gas
        state substate returnData)
      (Known CODE message (pc + 12) (stepHash Q R i v :: i :: rest) size
        ((0xa0, Q) :: (0xa0 + 0x26, R) :: F) (gas - 63) state substate returnData) := by
  have hk1 := flatMap_outside hF1
  have hk2 := flatMap_outside hF2
  simp only [stepPcs, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with rfl | rfl | rfl | rfl <;>
  · -- The value at 0xca, then the index at 0xc5.
    sp_stepK
    sp_stepK [hQ, hR, hk2, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceLT, decide_true,
      decide_false, ↓reduceIte, List.cons_append, List.nil_append, Bool.false_eq_true]
    sp_stepK
    sp_stepK
    sp_stepK [hQ, hR, hk1, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceLT, decide_true,
      decide_false, ↓reduceIte, List.cons_append, List.nil_append, Bool.false_eq_true]
    -- The hash of the 62 bytes of the buffer.
    sp_stepK
    sp_stepK
    refine Triple.seq (keccak256_known_read (by sp_code) (by sp_code)
      (readFacts_step (k := 0) (by decide) rfl (size_wordBytes v) hQ hR) (by evm_mem; omega)) ?_
    refine Triple.of_imp fun _ h => ?_
    rw [show gas - 21 - keccak256Cost 62#256 = gas - 63 from by evm_mem; omega] at h
    exact h.mono fun f hf => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)

/-- One hash of position 1, at 0x50, which keeps the facts. -/
theorem hashStep1 {pc : Nat} (hpc : pc ∈ stepPcs 1)
    {v i : U256} {rest : List U256} {size : Nat} {Q R : ByteArray} {F : List (Nat × ByteArray)}
    (hQ : Q.size = 37) (hR : R.size = 4) (hsize : 0x140 ≤ size) (hrest : rest.length ≤ 16)
    (hF1 : ∀ f ∈ F, Apart 0x75 1 f = true) (hF2 : ∀ f ∈ F, Apart 0x7a 32 f = true)
    (hgas : 63 ≤ gas) :
    Hoare fork (Known CODE message pc (v :: i :: rest) size ((0x50, Q) :: (0x50 + 0x26, R) :: F) gas
        state substate returnData)
      (Known CODE message (pc + 12) (stepHash Q R i v :: i :: rest) size
        ((0x50, Q) :: (0x50 + 0x26, R) :: F) (gas - 63) state substate returnData) := by
  have hk1 := flatMap_outside hF1
  have hk2 := flatMap_outside hF2
  simp only [stepPcs, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with rfl | rfl | rfl | rfl <;>
  · -- The value at 0x7a, then the index at 0x75.
    sp_stepK
    sp_stepK [hQ, hR, hk2, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceLT, decide_true,
      decide_false, ↓reduceIte, List.cons_append, List.nil_append, Bool.false_eq_true]
    sp_stepK
    sp_stepK
    sp_stepK [hQ, hR, hk1, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceLT, decide_true,
      decide_false, ↓reduceIte, List.cons_append, List.nil_append, Bool.false_eq_true]
    -- The hash of the 62 bytes of the buffer.
    sp_stepK
    sp_stepK
    refine Triple.seq (keccak256_known_read (by sp_code) (by sp_code)
      (readFacts_step (k := 1) (by decide) rfl (size_wordBytes v) hQ hR) (by evm_mem; omega)) ?_
    refine Triple.of_imp fun _ h => ?_
    rw [show gas - 21 - keccak256Cost 62#256 = gas - 63 from by evm_mem; omega] at h
    exact h.mono fun f hf => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)

/-- One hash of position 2, at 0, which keeps the facts. -/
theorem hashStep2 (hfork : .shapella ≤ fork) {pc : Nat} (hpc : pc ∈ stepPcs 2)
    {v i : U256} {rest : List U256} {size : Nat} {Q R : ByteArray} {F : List (Nat × ByteArray)}
    (hQ : Q.size = 37) (hR : R.size = 4) (hsize : 0x140 ≤ size) (hrest : rest.length ≤ 16)
    (hF1 : ∀ f ∈ F, Apart 0x25 1 f = true) (hF2 : ∀ f ∈ F, Apart 0x2a 32 f = true)
    (hgas : 62 ≤ gas) :
    Hoare fork (Known CODE message pc (v :: i :: rest) size ((0, Q) :: (0 + 0x26, R) :: F) gas
        state substate returnData)
      (Known CODE message (pc + 11) (stepHash Q R i v :: i :: rest) size
        ((0, Q) :: (0 + 0x26, R) :: F) (gas - 62) state substate returnData) := by
  have hk1 := flatMap_outside hF1
  have hk2 := flatMap_outside hF2
  simp only [stepPcs, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with rfl | rfl | rfl | rfl <;>
  · -- The value at 0x2a, then the index at 0x25.
    sp_stepK
    sp_stepK [hQ, hR, hk2, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceLT, decide_true,
      decide_false, ↓reduceIte, List.cons_append, List.nil_append, Bool.false_eq_true]
    sp_stepK
    sp_stepK
    sp_stepK [hQ, hR, hk1, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceLT, decide_true,
      decide_false, ↓reduceIte, List.cons_append, List.nil_append, Bool.false_eq_true]
    -- The hash of the 62 bytes of the buffer.
    sp_stepK
    sp_stepK
    refine Triple.seq (keccak256_known_read (by sp_code) (by sp_code)
      (readFacts_step (k := 2) (by decide) rfl (size_wordBytes v) hQ hR) (by evm_mem; omega)) ?_
    refine Triple.of_imp fun _ h => ?_
    rw [show gas - 20 - keccak256Cost 62#256 = gas - 62 from by evm_mem; omega] at h
    exact h.mono fun f hf => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)

/-- **One hash of a chain** in the buffer of position `k`, over the facts of the chains. -/
theorem chainStep (hfork : .shapella ≤ fork) {k pc : Nat} (hk : k < 3) (hpc : pc ∈ stepPcs k)
    {v i : U256} {rest : List U256} {w0 e : U256} {L E : ByteArray} {size : Nat}
    (hsize : 0x140 ≤ size) (hrest : rest.length ≤ 16) (hgas : stepGas k ≤ gas) :
    Hoare fork (Known CODE message pc (v :: i :: rest) size (chainFacts w0 e L E) gas state
        substate returnData)
      (Known CODE message (pc + stepLen k)
        (stepWord w0 (posWord k e) i v :: i :: rest) size (chainFacts w0 e L E)
        (gas - stepGas k) state substate returnData) := by
  have hQ : ∀ w1 : U256, (headBytes w0 w1).size = 37 := fun w1 => by
    simp only [headBytes, ByteArray.size_append, size_wordBytes,
      size_memoryReadBytes (show 0 + 5 ≤ (wordBytes w1).size by rw [size_wordBytes]; omega)]
  have hR : ∀ w1 : U256, (tailBytes w1).size = 4 := fun w1 =>
    size_memoryReadBytes (by rw [size_wordBytes]; omega)
  -- The buffer of position `k` goes first, and the other facts lie apart from its writes.
  have hsub : ∀ f ∈ (bufferAt k, headBytes w0 (posWord k e)) ::
      (bufferAt k + 0x26, tailBytes (posWord k e)) :: chainFacts w0 e L E,
      f ∈ chainFacts w0 e L E := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp [bufferAt]
    rcases List.mem_cons.mp hf with rfl | hf
    · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp [bufferAt]
    exact hf
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · exact Triple.seq (Triple.of_imp fun _ h => h.mono hsub)
      ((hashStep0 (Q := headBytes w0 (posWord 0 e)) (R := tailBytes (posWord 0 e))
        (F := chainFacts w0 e L E) hpc (hQ _) (hR _) hsize hrest
        (fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hR])
        (fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hR])
        hgas).consequence (fun _ h => h) fun _ h => h.mono fun f hf =>
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf))
  · exact Triple.seq (Triple.of_imp fun _ h => h.mono hsub)
      ((hashStep1 (Q := headBytes w0 (posWord 1 e)) (R := tailBytes (posWord 1 e))
        (F := chainFacts w0 e L E) hpc (hQ _) (hR _) hsize hrest
        (fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hR])
        (fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hR])
        hgas).consequence (fun _ h => h) fun _ h => h.mono fun f hf =>
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf))
  · exact Triple.seq (Triple.of_imp fun _ h => h.mono hsub)
      ((hashStep2 hfork (Q := headBytes w0 (posWord 2 e)) (R := tailBytes (posWord 2 e))
        (F := chainFacts w0 e L E) hpc (hQ _) (hR _) hsize hrest
        (fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hR])
        (fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hR])
        hgas).consequence (fun _ h => h) fun _ h => h.mono fun f hf =>
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf))

/-! ## The branches of a chain -/

/-- The first byte of chain `j` of a pass, and the first byte after the four chains. -/
def laneStart : Nat → Nat
  | 0 => 0x146
  | 1 => 0x192
  | 2 => 0x1de
  | 3 => 0x22b
  | _ => 0x278

/-- The digit `j` of a byte, the most significant first. -/
def digitOf (j b : Nat) : Nat := b / 4 ^ (3 - j) % 4

/-- The three tests of chain `j` on a byte `b`: digit 3, then a high bit, then a low bit. -/
theorem tests : ∀ j < 4, ∀ b < 256,
    (b &&& b / 2 &&& 64 / 4 ^ j ≠ 0 ↔ digitOf j b = 3) ∧
      (b &&& 128 / 4 ^ j ≠ 0 ↔ digitOf j b = 2 ∨ digitOf j b = 3) ∧
      (b &&& 64 / 4 ^ j ≠ 0 ↔ digitOf j b = 1 ∨ digitOf j b = 3) := by
  unfold digitOf
  decide +kernel

/-- The three tests of chain `j` as the code makes them, on the byte of a pass. -/
theorem laneTests {j : Nat} (hj : j < 4) {db th : U256} (hdb : db.toNat < 256)
    (hth : th = bitwiseAnd db (bitwiseShr 1#256 db)) :
    (bitwiseAnd (BitVec.ofNat 256 (64 / 4 ^ j)) th ≠ 0 ↔ digitOf j db.toNat = 3) ∧
      (bitwiseAnd (BitVec.ofNat 256 (128 / 4 ^ j)) db ≠ 0 ↔
        digitOf j db.toNat = 2 ∨ digitOf j db.toNat = 3) ∧
      (bitwiseAnd (BitVec.ofNat 256 (64 / 4 ^ j)) db ≠ 0 ↔
        digitOf j db.toNat = 1 ∨ digitOf j db.toNat = 3) := by
  obtain ⟨t3, t2, t1⟩ := tests j hj db.toNat hdb
  have hm : ∀ m, m < 256 → (BitVec.ofNat 256 m : U256).toNat = m := fun m hm => by
    rw [BitVec.toNat_ofNat]; omega
  have h64 : 64 / 4 ^ j < 256 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  have h128 : 128 / 4 ^ j < 256 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  subst hth
  simp only [ne_eq, eq_zero_iff, toNat_bitwiseAnd, toNat_bitwiseShr, hm _ h64, hm _ h128,
    show (1#256 : U256).toNat = 1 from rfl, pow_one] at t3 t2 t1 ⊢
  rw [Nat.and_comm (64 / 4 ^ j), Nat.and_comm (128 / 4 ^ j), Nat.and_comm (64 / 4 ^ j)]
  exact ⟨t3, t2, t1⟩

/-- The gas of a chain at the digit `d`, up to the store of its end. -/
def bodyGas : Nat → Nat
  | 0 => 278
  | 1 => 215
  | 2 => 129
  | _ => 44

end LeanXmssFv
