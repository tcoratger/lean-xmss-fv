module

public import LeanXmssFv.Lanes
public import LeanXmssFv.Grown

/-!
# The passes of the chains

- A pass reads one byte of the digest and runs its four chains, which store their ends.
- The 20 passes run the 80 chains, while memory grows to hold the chain ends.
-/

@[expose] public section

namespace LeanXmssFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-! ## The ends of the chains -/

/-- Digit `i` of the digest, the most significant first. -/
def digitAt (dg : U256) (i : Nat) : Nat := dg.toNat / 2 ^ (254 - 2 * i) % 4

/-- The end of chain `i`: its value in the signature, hashed from its digit on. -/
abbrev endWord (message : Message fork) (w0 e dg : U256) (i : Nat) : U256 :=
  chainWord w0 e (BitVec.ofNat 256 i) (loadWord message.data (0xf8 + 20 * i) 32) (digitAt dg i)

/-- The 20-byte ends of the first `k` chains. -/
def ends (message : Message fork) (w0 e dg : U256) : Nat → ByteArray
  | 0 => .empty
  | k + 1 => ends message w0 e dg k ++ memoryReadBytes (wordBytes (endWord message w0 e dg k)) 0 20

/-- The ends of the first `k` chains hold 20 bytes each. -/
theorem size_ends (w0 e dg : U256) : ∀ k, (ends message w0 e dg k).size = 20 * k
  | 0 => rfl
  | k + 1 => by
    rw [ends, ByteArray.size_append, size_ends w0 e dg k,
      size_memoryReadBytes (by rw [size_wordBytes]; omega)]
    omega

/-- The top of memory during the chains: the last end is stored from 0x746 to 0x766. -/
def CHAIN_TOP : Nat := 0x780

/-- The byte of pass `p`: byte `p` of the digest. -/
abbrev dbW (dg : U256) (p : Nat) : U256 := getByte (bitwiseShr 2#256 (BitVec.ofNat 256 (4 * p))) dg

/-- The digits 3 of the byte of pass `p`, as the code computes them. -/
abbrev thW (dg : U256) (p : Nat) : U256 := bitwiseAnd (dbW dg p) (bitwiseShr 1#256 (dbW dg p))

/-- The byte of pass `p` is byte `p` of the digest. -/
theorem toNat_dbW (dg : U256) {p : Nat} (hp : p < 20) :
    (dbW dg p).toNat = dg.toNat / 2 ^ ((31 - p) * 8) % 256 := by
  have h : (bitwiseShr 2#256 (BitVec.ofNat 256 (4 * p))).toNat = p := by
    rw [toNat_bitwiseShr, BitVec.toNat_ofNat, show (2#256 : U256).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  rw [toNat_getByte _ _ (by omega), h]

/-- Digit `j` of the byte of pass `p` is digit `4 p + j` of the digest. -/
theorem digitOf_dbW (dg : U256) {j p : Nat} (hj : j < 4) (hp : p < 20) :
    digitOf j (dbW dg p).toNat = digitAt dg (4 * p + j) := by
  rw [digitOf, digitAt, toNat_dbW dg hp,
    show 254 - 2 * (4 * p + j) = (31 - p) * 8 + 2 * (3 - j) by omega, Nat.pow_add,
    ← Nat.div_div_eq_div_mul, Nat.pow_mul]
  generalize dg.toNat / 2 ^ ((31 - p) * 8) = y
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
  simp only [Nat.reduceSub, Nat.reducePow, Nat.reduceMul] <;> omega

/-! ## One chain over frames whose memory grows -/

/-- The end stored after the ends of the first chains joins them. -/
theorem Grown.storeEnd {pc : Nat} {stack : List U256} {lo top b : Nat} {w0 e w : U256}
    {L E : ByteArray} {s : Nat} {evm : Evm fork Nat} (hL : L.size = 42) (hs : s = 0x11a + E.size)
    (h : Grown CODE message pc stack lo top ((s, wordBytes w) :: keep s 32 (chainFacts w0 e L E)) b
      state substate returnData evm) :
    Grown CODE message pc stack lo top
      (chainFacts w0 e L (E ++ memoryReadBytes (wordBytes w) 0 20)) b state substate returnData
      evm := by
  have hQ : ∀ w1 : U256, (headBytes w0 w1).size = 37 := fun w1 => by
    simp only [headBytes, ByteArray.size_append, size_wordBytes,
      size_memoryReadBytes (show 0 + 5 ≤ (wordBytes w1).size by rw [size_wordBytes]; omega)]
  have hR : ∀ w1 : U256, (tailBytes w1).size = 4 := fun w1 =>
    size_memoryReadBytes (by rw [size_wordBytes]; omega)
  -- Every fact of the chains ends at or before the stored end.
  have hkeep : keep s 32 (chainFacts w0 e L E) = chainFacts w0 e L E := by
    refine flatMap_outside fun f hf => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Apart, hQ, hR, hL, decide_eq_true_eq, Bool.or_eq_true] <;> omega
  obtain ⟨size, gas, hlo, hb, hk⟩ := h
  rw [hkeep] at hk
  have h1 := hk.read (offset := 0) (length := 20) List.mem_cons_self
    (by rw [size_wordBytes]; omega)
  have h2 := h1.join (start := 0x11a) (first := E) (second := memoryReadBytes (wordBytes w) 0 20)
    (by simp) (by rw [← hs, ← Nat.add_zero s]; exact List.mem_cons_self)
  exact ⟨size, gas, hlo, hb, h2.mono fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp⟩

/-- The store of the end of chain `j` of a pass, below the top of memory. -/
theorem storeLane {j : Nat} (hj : j < 4) {start w : U256} {rest : List U256} {lo budget : Nat}
    {facts : List (Nat × ByteArray)} (htop : start.toNat + 32 ≤ CHAIN_TOP) (hb : 3 ≤ budget) :
    Hoare fork (Grown CODE message (laneStart (j + 1) - 4) (start :: w :: rest) lo CHAIN_TOP facts
        budget state substate returnData)
      (Grown CODE message (laneStart (j + 1) - 4 + 1) rest lo CHAIN_TOP
        ((start.toNat, wordBytes w) :: keep start.toNat 32 facts) (budget - 3) state substate
        returnData) := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    simp only [laneStart, Nat.reduceAdd, Nat.reduceSub] <;>
    exact Grown.mstore (by sp_code) (by sp_code) htop (by decide) hb

/-- After the store of its end, chain `j` adds 1 to the index. -/
theorem nextIndex {j : Nat} (hj : j < 4) {i : U256} {rest : List U256} {size gas : Nat}
    {facts : List (Nat × ByteArray)} (hrest : rest.length ≤ 16) (hgas : 6 ≤ gas) :
    Hoare fork (Known CODE message (laneStart (j + 1) - 4 + 1) (i :: rest) size facts gas state
        substate returnData)
      (Known CODE message (laneStart (j + 1)) (add 1#256 i :: rest) size facts (gas - 6) state
        substate returnData) := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
  · simp only [laneStart, Nat.reduceAdd, Nat.reduceSub]
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h

/-- The gas of a chain at the digit `d`: its body, the store of its end and the next index. -/
def chainGas (d : Nat) : Nat := bodyGas d + 9

/-- **Chain `4 p + j`**, the chain `j` of pass `p`: it stores its end after the ends before it. -/
theorem lane (hfork : .shapella ≤ fork) {j p : Nat} (hj : j < 4) (hp : p < 20)
    {dg e P w0 : U256} {L : ByteArray} (hL : L.size = 42) {budget : Nat}
    (hb : chainGas (digitAt dg (4 * p + j)) ≤ budget) :
    Hoare fork (Grown CODE message (laneStart j) [BitVec.ofNat 256 (4 * p + j), dbW dg p, thW dg p,
        BitVec.ofNat 256 (80 * p), dg, e, P] 0x140 CHAIN_TOP
        (chainFacts w0 e L (ends message w0 e dg (4 * p + j))) budget state substate returnData)
      (Grown CODE message (laneStart (j + 1)) [BitVec.ofNat 256 (4 * p + j + 1), dbW dg p,
        thW dg p, BitVec.ofNat 256 (80 * p), dg, e, P] 0x140 CHAIN_TOP
        (chainFacts w0 e L (ends message w0 e dg (4 * p + j + 1)))
        (budget - chainGas (digitAt dg (4 * p + j))) state substate returnData) := by
  unfold chainGas at hb ⊢
  have hdb : (dbW dg p).toNat < 256 := by rw [toNat_dbW dg hp]; exact Nat.mod_lt _ (by decide)
  have hd := digitOf_dbW dg hj hp
  -- The body of the chain, up to the store of its end.
  refine Triple.seq (Grown.lift (cost := bodyGas (digitOf j (dbW dg p).toNat))
    (fun size gas hs hg => laneBody hfork hj hs hdb rfl hg) (by rw [hd]; omega)) ?_
  -- The store of the end, after the ends of the chains before it, while memory grows.
  have hstart : (add (BitVec.ofNat 256 (0x11a + 20 * j)) (BitVec.ofNat 256 (80 * p))).toNat =
      0x11a + 20 * (4 * p + j) := by
    rw [add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  refine Triple.seq (storeLane hj (by rw [hstart]; unfold CHAIN_TOP; omega) (by rw [hd]; omega)) ?_
  -- The next index.
  refine Triple.seq (Grown.lift (cost := 6) (fun size gas _ hg => nextIndex hj (by simp) hg)
    (by rw [hd]; omega)) ?_
  refine Triple.of_imp fun evm h => ?_
  rw [hstart] at h
  have h' := Grown.storeEnd hL (by rw [size_ends]) h
  have hi : add 1#256 (BitVec.ofNat 256 (4 * p + j)) = BitVec.ofNat 256 (4 * p + j + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [add, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hv : (add (BitVec.ofNat 256 (0xf8 + 20 * j)) (BitVec.ofNat 256 (80 * p))).toNat =
      0xf8 + 20 * (4 * p + j) := by
    rw [add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [hi, hv, hd] at h'
  have hg : budget - bodyGas (digitAt dg (4 * p + j)) - 3 - 6 =
      budget - (bodyGas (digitAt dg (4 * p + j)) + 9) := by omega
  rw [hg] at h'
  exact h'

/-! ## One pass -/

/-- From 0x13b, a pass reads its byte of the digest and the digits 3 in it. -/
theorem passStart (hfork : .shapella ≤ fork) {p : Nat} {dg e P : U256} {size gas : Nat}
    {facts : List (Nat × ByteArray)} (hgas : 34 ≤ gas) :
    Hoare fork (Known CODE message 0x13b [BitVec.ofNat 256 (4 * p), BitVec.ofNat 256 (80 * p), dg,
        e, P] size facts gas state substate returnData)
      (Known CODE message 0x149 [BitVec.ofNat 256 (4 * p), dbW dg p, thW dg p,
        BitVec.ofNat 256 (80 * p), dg, e, P] size facts (gas - 34) state substate returnData) := by
  iterate 12 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- From 0x27c, a pass that is not the last moves to the next one, at 0x13b. -/
theorem passNext {p : Nat} (hp : p + 1 < 20) {db th dg e P : U256} {size gas : Nat}
    {facts : List (Nat × ByteArray)} (hgas : 41 ≤ gas) :
    Hoare fork (Known CODE message 0x27c [BitVec.ofNat 256 (4 * p + 3 + 1), db, th,
        BitVec.ofNat 256 (80 * p), dg, e, P] size facts gas state substate returnData)
      (Known CODE message 0x13b [BitVec.ofNat 256 (4 * (p + 1)), BitVec.ofNat 256 (80 * (p + 1)),
        dg, e, P] size facts (gas - 41) state substate returnData) := by
  have hne : bitwiseXor 80#256 (BitVec.ofNat 256 (4 * p + 3 + 1)) ≠ 0 := fun h => by
    simp only [xor_eq_zero, BitVec.toNat_ofNat] at h
    omega
  have hi : BitVec.ofNat 256 (4 * p + 3 + 1) = BitVec.ofNat 256 (4 * (p + 1)) := by
    congr 1
  have hptr : add 80#256 (BitVec.ofNat 256 (80 * p)) = BitVec.ofNat 256 (80 * (p + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [add, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  iterate 12 sp_stepK
  rw [hi, hptr]
  exact Triple.of_imp fun _ h => h

/-- From 0x27c, the last pass leaves the loop, at 0x28c. -/
theorem passLast {db th dg e P : U256} {size gas : Nat} {facts : List (Nat × ByteArray)}
    (hgas : 41 ≤ gas) :
    Hoare fork (Known CODE message 0x27c [BitVec.ofNat 256 (4 * 19 + 3 + 1), db, th,
        BitVec.ofNat 256 (80 * 19), dg, e, P] size facts gas state substate returnData)
      (Known CODE message 0x28c [80#256, 1600#256, dg, e, P] size facts (gas - 41) state substate
        returnData) := by
  iterate 12 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The gas of pass `p`: its start, its four chains and its end. -/
def passGas (dg : U256) (p : Nat) : Nat :=
  34 + chainGas (digitAt dg (4 * p)) + chainGas (digitAt dg (4 * p + 1)) +
    chainGas (digitAt dg (4 * p + 2)) + chainGas (digitAt dg (4 * p + 3)) + 41

/-- Where pass `p` ends: at the start of the next pass, or after the loop for the last one. -/
def passEnd (p : Nat) : Nat := if p + 1 < 20 then 0x13b else 0x28c

/-- **Pass `p`**: its four chains store their ends after the ends of the passes before it. -/
theorem pass (hfork : .shapella ≤ fork) {p : Nat} (hp : p < 20) {dg e P w0 : U256} {L : ByteArray}
    (hL : L.size = 42) {budget : Nat} (hb : passGas dg p ≤ budget) :
    Hoare fork (Grown CODE message 0x13b [BitVec.ofNat 256 (4 * p), BitVec.ofNat 256 (80 * p), dg,
        e, P] 0x140 CHAIN_TOP (chainFacts w0 e L (ends message w0 e dg (4 * p))) budget state
        substate returnData)
      (Grown CODE message (passEnd p) [BitVec.ofNat 256 (4 * (p + 1)),
        BitVec.ofNat 256 (80 * (p + 1)), dg, e, P] 0x140 CHAIN_TOP
        (chainFacts w0 e L (ends message w0 e dg (4 * (p + 1)))) (budget - passGas dg p) state
        substate returnData) := by
  unfold passGas at hb ⊢
  have h0 : chainGas (digitAt dg (4 * p + 0)) = chainGas (digitAt dg (4 * p)) := rfl
  refine Triple.seq (Grown.lift (cost := 34) (fun _ _ _ hg => passStart hfork hg) (by omega)) ?_
  refine Triple.seq (lane hfork (j := 0) (by decide) hp hL (by omega)) ?_
  refine Triple.seq (lane hfork (j := 1) (by decide) hp hL (by omega)) ?_
  refine Triple.seq (lane hfork (j := 2) (by decide) hp hL (by omega)) ?_
  refine Triple.seq (lane hfork (j := 3) (by decide) hp hL (by omega)) ?_
  rw [show 4 * p + 3 + 1 = 4 * (p + 1) by omega]
  have hg : budget - 34 - chainGas (digitAt dg (4 * p + 0)) - chainGas (digitAt dg (4 * p + 1)) -
      chainGas (digitAt dg (4 * p + 2)) - chainGas (digitAt dg (4 * p + 3)) - 41 =
      budget - (34 + chainGas (digitAt dg (4 * p)) + chainGas (digitAt dg (4 * p + 1)) +
        chainGas (digitAt dg (4 * p + 2)) + chainGas (digitAt dg (4 * p + 3)) + 41) := by
    omega
  unfold passEnd
  split
  · next hn =>
    refine (Grown.lift (cost := 41) (budget := budget - 34 - chainGas (digitAt dg (4 * p + 0)) -
      chainGas (digitAt dg (4 * p + 1)) - chainGas (digitAt dg (4 * p + 2)) -
      chainGas (digitAt dg (4 * p + 3))) (fun _ _ _ hg => passNext hn hg) (by omega)).consequence
      (fun _ h => h) fun _ h => by rw [← hg]; exact h
  · next hn =>
    obtain rfl : p = 19 := by omega
    refine (Grown.lift (cost := 41) (budget := budget - 34 - chainGas (digitAt dg (4 * 19 + 0)) -
      chainGas (digitAt dg (4 * 19 + 1)) - chainGas (digitAt dg (4 * 19 + 2)) -
      chainGas (digitAt dg (4 * 19 + 3))) (fun _ _ _ hg => passLast hg) (by omega)).consequence
      (fun _ h => h) fun _ h => by rw [← hg]; exact h

end LeanXmssFv
