module

public import LeanXmssFv.Verify

/-!
# The body of the verifier

- From 0x69, the code returns 1 when the scheme accepts the arguments, and 0 otherwise.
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

/-- Word 1 of the buffer of position 0 is the low bits of the leaf index. -/
theorem posWord_zero (e : U256) : posWord 0 e = eLo e := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_bitwiseOr, Nat.zero_mul, toNat_ofNat_lt (by decide), Nat.zero_or]

/-- The growth of memory from 0x140 to the top of the chains, at 0x780. -/
def GROWTH_GAS : Nat := 157

/-- The frame after the setup is a frame of the chains, before any chain. -/
theorem toChains {dg e P : U256} {gas : Nat} (hgas : GROWTH_GAS ≤ gas) :
    Hoare fork (Known CODE message 0x13b [0, 0, dg, e, P] 0x140
        [(0xf0, wordBytes (bitwiseOr 65536#256 (chainW0 P e))), (0x110, wordBytes (eLo e)),
          (0xc0, wordBytes (eLo e)), (0xa0, wordBytes (chainW0 P e)),
          (0x70, wordBytes (bitwiseOr 95780971304118053647396689196894323976171195136475136#256
            (eLo e))), (0x50, wordBytes (chainW0 P e)),
          (0x20, wordBytes (bitwiseOr 191561942608236107294793378393788647952342390272950272#256
            (eLo e))), (0, wordBytes (chainW0 P e))]
        gas state substate returnData)
      (Grown CODE message 0x13b [0, 0, dg, e, P] 0x140 CHAIN_TOP
        (chainFacts (chainW0 P e) e (wordBytes (bitwiseOr 65536#256 (chainW0 P e)) ++
          memoryReadBytes (wordBytes (eLo e)) 0 10) (ends message (chainW0 P e) e dg 0))
        (gas - GROWTH_GAS) state substate returnData) := by
  refine Triple.of_imp fun evm h => ⟨0x140, gas, Nat.le_refl _, ?_, ?_⟩
  · have h1 : memoryGasCost (max 0x140 CHAIN_TOP) = 187 := by decide
    have h2 : memoryGasCost 0x140 = 30 := by decide
    unfold GROWTH_GAS at hgas ⊢
    omega
  -- Each buffer: its word 0, then the first 5 bytes of word 1, and the 4 bytes after the index.
  have hw1 : (BitVec.ofNat 256 (1 * 2 ^ 176) : U256) =
      95780971304118053647396689196894323976171195136475136#256 := rfl
  have hw2 : (BitVec.ofNat 256 (2 * 2 ^ 176) : U256) =
      191561942608236107294793378393788647952342390272950272#256 := rfl
  have r1 := h.read (start := 0xc0) (offset := 0) (length := 5) (bytes := wordBytes (eLo e))
    (by simp)
    (by rw [size_wordBytes]; omega)
  have r2 := r1.read (start := 0xc0) (offset := 6) (length := 4) (bytes := wordBytes (eLo e))
    (by simp)
    (by rw [size_wordBytes]; omega)
  have r3 := r2.read (start := 0x70) (offset := 0) (length := 5)
    (bytes := wordBytes (bitwiseOr 95780971304118053647396689196894323976171195136475136#256 (eLo e))) (by simp)
    (by rw [size_wordBytes]; omega)
  have r4 := r3.read (start := 0x70) (offset := 6) (length := 4)
    (bytes := wordBytes (bitwiseOr 95780971304118053647396689196894323976171195136475136#256 (eLo e))) (by simp)
    (by rw [size_wordBytes]; omega)
  have r5 := r4.read (start := 0x20) (offset := 0) (length := 5)
    (bytes := wordBytes (bitwiseOr 191561942608236107294793378393788647952342390272950272#256 (eLo e))) (by simp)
    (by rw [size_wordBytes]; omega)
  have r6 := r5.read (start := 0x20) (offset := 6) (length := 4)
    (bytes := wordBytes (bitwiseOr 191561942608236107294793378393788647952342390272950272#256 (eLo e))) (by simp)
    (by rw [size_wordBytes]; omega)
  have r7 := r6.read (start := 0x110) (offset := 0) (length := 10) (bytes := wordBytes (eLo e))
    (by simp)
    (by rw [size_wordBytes]; omega)
  have j1 := r7.join (start := 0xa0) (first := wordBytes (chainW0 P e))
    (second := memoryReadBytes (wordBytes (eLo e)) 0 5) (by simp) (by simp [size_wordBytes])
  have j2 := j1.join (start := 0x50) (first := wordBytes (chainW0 P e))
    (second := memoryReadBytes (wordBytes (bitwiseOr
      95780971304118053647396689196894323976171195136475136#256 (eLo e))) 0 5)
    (by simp) (by simp [size_wordBytes])
  have j3 := j2.join (start := 0) (first := wordBytes (chainW0 P e))
    (second := memoryReadBytes (wordBytes (bitwiseOr
      191561942608236107294793378393788647952342390272950272#256 (eLo e))) 0 5)
    (by simp) (by simp [size_wordBytes])
  have j4 := j3.join (start := 0xf0) (first := wordBytes (bitwiseOr 65536#256 (chainW0 P e)))
    (second := memoryReadBytes (wordBytes (eLo e)) 0 10) (by simp) (by simp [size_wordBytes])
  have j5 := known_addEmpty (s := 0x11a) j4 (by omega)
  refine j5.mono fun f hf => ?_
  simp only [chainFacts, headBytes, tailBytes, posWord_zero, ends, List.mem_cons,
    List.not_mem_nil, or_false] at hf ⊢
  simp only [posWord, hw1, hw2] at hf ⊢
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- From 0x28c, the code hashes the one-time key, climbs the 32 levels and answers. -/
theorem tail (hfork : .shapella ≤ fork) {dg e P : U256} {L E : ByteArray} {size gas : Nat}
    (hsize : 0x140 ≤ size) (hL : L.size = 42) (hE : E.size = 1600) (he : e.toNat < 2 ^ 32)
    (hgas : 371 + 191 * 32 + 32 ≤ gas) :
    Spec fork (Known CODE message (loopPc 20) [BitVec.ofNat 256 (4 * 20),
        BitVec.ofNat 256 (80 * 20), dg, e, P] size (chainFacts (chainW0 P e) e L E) gas state
        substate returnData)
      (fun evm => Answer state (some (rootWord message.data (nodeW message.data
        (bitwiseOr 131072#256 P) e.toNat (keccak (L ++ E)) 32))) evm ∧
        evm.substate = substate) := by
  have hec : ecN e.toNat 0 = e := by
    simp only [ecN, Nat.pow_zero, Nat.div_one, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine Spec.seq (leafHash hfork hsize hL hE (by omega)) ?_
  refine Spec.seq ((levels hfork he hsize 32 le_rfl (gas - 371) (by omega)).consequence
    (fun _ h => by rw [hec]; exact h) fun _ h => h) ?_
  exact finish hfork hsize (by omega)

/-- The gas of the body from 0x69: the digest, the digit sum, the setup, the growth of memory,
the 20 passes, the one-time key, the 32 levels and the answer. -/
def BODY_GAS : Nat := 151 + 77 + 10 + 138 + GROWTH_GAS + PASSES_GAS + 371 + 191 * 32 + 32

/-- **The body.** From 0x69, the code returns the verdict that the scheme gives on the call.

The state it ends with reads as the start state, and it keeps the substate. -/
theorem body (hfork : .shapella ≤ fork) {gas : Nat} (he : (EW message).toNat < 2 ^ 32)
    (hgas : BODY_GAS ≤ gas) :
    Spec fork (Known CODE message 0x69 [M1 message, EW message, PW message, ROOT message] 0 []
        gas state substate returnData)
      (fun evm => Answer state (some (if gapWord (callDigest message) = 0 then
        rootWord message.data (nodeW message.data (treeW0 message) (EW message).toNat
          (leafWord message) 32) else 0)) evm ∧ evm.substate = substate) := by
  unfold BODY_GAS GROWTH_GAS PASSES_GAS at hgas
  -- Phase: the digest and the sum of its digits.
  refine Spec.seq (digest hfork (by omega)) ?_
  refine Spec.seq (codeword hfork (by omega)) ?_
  by_cases hg : gapWord (callDigest message) = 0
  swap
  · -- Digits of another sum return the word 0, before any chain.
    rw [ite_eq_right hg]
    exact failsFalse hfork (Or.inr ⟨rfl, rfl⟩) hg (by simp) (by omega)
  rw [ite_eq_left hg]
  refine Spec.seq (checkPasses (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    hg (by omega)) ?_
  -- Phase: the setup of the buffers, then the 80 chains while memory grows.
  refine Spec.seq (setup hfork (by omega)) ?_
  refine Spec.seq (toChains (message := message) (by unfold GROWTH_GAS; omega)) ?_
  have hsum := (gapWord_eq_zero _).mp hg
  have hpg : passesGas (digestWord message (M1 message) (EW message) (PW message) (ROOT message))
      20 ≤ 12580 := passesGas_le hsum
  refine Spec.seq (passes hfork (by
    simp only [ByteArray.size_append, size_wordBytes,
      size_memoryReadBytes (show 0 + 10 ≤ (wordBytes (eLo (EW message))).size by
        rw [size_wordBytes]; omega)]) 20 le_rfl _
    (by unfold GROWTH_GAS; omega)) ?_
  -- Phase: the one-time key, the 32 levels and the answer, with memory grown.
  intro evm hG
  obtain ⟨size, g, hlo, hb, hk⟩ := hG.known
  unfold GROWTH_GAS at hb
  have hL : (wordBytes (bitwiseOr 65536#256 (chainW0 (PW message) (EW message))) ++
      memoryReadBytes (wordBytes (eLo (EW message))) 0 10).size = 42 := by
    simp only [ByteArray.size_append, size_wordBytes,
      size_memoryReadBytes (show 0 + 10 ≤ (wordBytes (eLo (EW message))).size by
        rw [size_wordBytes]; omega)]
  have hE : (ends message (chainW0 (PW message) (EW message)) (EW message)
      (digestWord message (M1 message) (EW message) (PW message) (ROOT message)) (4 * 20)).size =
      1600 := size_ends _ _ _ _
  exact tail hfork hlo hL hE he (by omega) evm hk

end LeanXmssFv
