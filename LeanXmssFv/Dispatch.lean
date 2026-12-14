module

public import LeanXmssFv.Decode
public import LeanXmssFv.Steps
public import EthLib.Execution.Proofs.Blocks.SystemCall.Contract

/-!
# The dispatcher

- The code checks the value, the selector and the head of the calldata.
- A failed check reverts with no output, and a signature of another length returns 0.
-/

@[expose] public section

namespace LeanXmssFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (Answer)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray} {gas : Nat}

/-! ## Stops -/

/-- A frame that reverted with no output and kept the state and the substate answers nothing. -/
theorem answer_none_of_halted {g : Nat} {evm : Evm fork Nat}
    (h : Halted true .empty g state substate evm) :
    Answer state none evm ∧ evm.substate = substate := by
  obtain ⟨-, herr, hout, -, hst, hss⟩ := h
  exact ⟨⟨hst ▸ EthLib.Execution.State.TransactionState.ReadsAs.refl _, by simpa using herr,
    hout⟩, hss⟩

/-- A frame that returned a word and kept the state and the substate answers that word. -/
theorem answer_some_of_halted {g : Nat} {w : U256} {evm : Evm fork Nat}
    (h : Halted false (wordBytes w) g state substate evm) :
    Answer state (some w) evm ∧ evm.substate = substate := by
  obtain ⟨-, herr, hout, -, hst, hss⟩ := h
  exact ⟨⟨hst ▸ EthLib.Execution.State.TransactionState.ReadsAs.refl _, by simpa using herr,
    hout⟩, hss⟩

/-- From 0x2f5, the code reverts with no output. -/
theorem revertAt (hfork : .shapella ≤ fork) {size : Nat} {S : List U256}
    {facts : List (Nat × ByteArray)} (hS : S.length ≤ 16) (hgas : 5 ≤ gas) :
    Spec fork (Known CODE message 0x2f5 S size facts gas state substate returnData)
      (fun evm => Answer state none evm ∧ evm.substate = substate) := by
  iterate 3 sp_stepK
  intro evm hk
  exact (revert_none (Nat.le_trans (by decide) hfork) (by sp_code) (by sp_code)).consequence
    (fun _ h => h) (fun _ h => answer_none_of_halted h) evm hk.1

/-- From 0x2ed, the code returns the word 0, from memory of size 0 or 0xa0. -/
theorem returnFalse (hfork : .shapella ≤ fork) {size : Nat} {S : List U256}
    {facts : List (Nat × ByteArray)} (hsize : size = 0 ∨ size = 0xa0) (hS : S.length ≤ 16)
    (hgas : 16 ≤ gas) :
    Spec fork (Known CODE message 0x2ed S size facts gas state substate returnData)
      (fun evm => Answer state (some 0) evm ∧ evm.substate = substate) := by
  rcases hsize with rfl | rfl <;>
  · iterate 6 sp_stepK
    exact (return_known (by sp_code) (by sp_code) List.mem_cons_self (by simp [size_wordBytes])
      ).consequence (fun _ h => h) fun _ h => answer_some_of_halted h

/-- A check of the head that fails jumps to 0x2f5, which reverts with no output. -/
theorem checkFails (hfork : .shapella ≤ fork) {pc size : Nat} {c : U256} {S : List U256}
    {facts : List (Nat × ByteArray)}
    (hpc : pc = 0x04 ∨ pc = 0x0c ∨ pc = 0x1b ∨ pc = 0x4b ∨ pc = 0x56 ∨ pc = 0x60)
    (hc : c ≠ 0) (hS : S.length ≤ 16) (hgas : 15 ≤ gas) :
    Spec fork (Known CODE message pc (0x2f5 :: c :: S) size facts gas state substate returnData)
      (fun evm => Answer state none evm ∧ evm.substate = substate) := by
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · sp_stepK
    exact revertAt hfork hS (by omega)

/-- A check that passes falls through its jump. -/
theorem checkPasses {pc size : Nat} {c d : U256} {S : List U256} {facts : List (Nat × ByteArray)}
    (hpc : pc = 0x04 ∨ pc = 0x0c ∨ pc = 0x1b ∨ pc = 0x4b ∨ pc = 0x56 ∨ pc = 0x60 ∨ pc = 0x68 ∨
      pc = 0xff)
    (hc : c = 0) (hgas : 10 ≤ gas) :
    Hoare fork (Known CODE message pc (d :: c :: S) size facts gas state substate returnData)
      (Known CODE message (pc + 1) S size facts (gas - 10) state substate returnData) := by
  subst hc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · sp_stepK
    exact Triple.of_imp fun _ h => h

/-- A check of the signature that fails jumps to 0x2ed, which returns the word 0. -/
theorem failsFalse (hfork : .shapella ≤ fork) {pc size : Nat} {c : U256} {S : List U256}
    {facts : List (Nat × ByteArray)} (hpc : pc = 0x68 ∧ size = 0 ∨ pc = 0xff ∧ size = 0xa0)
    (hc : c ≠ 0) (hS : S.length ≤ 16) (hgas : 26 ≤ gas) :
    Spec fork (Known CODE message pc (0x2ed :: c :: S) size facts gas state substate returnData)
      (fun evm => Answer state (some 0) evm ∧ evm.substate = substate) := by
  rcases hpc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · sp_stepK
    exact returnFalse hfork (Or.inl rfl) hS (by omega)
  · sp_stepK
    exact returnFalse hfork (Or.inr rfl) hS (by omega)

/-! ## Segments -/

/-- From the first byte, the value. -/
theorem segA (hgas : 5 ≤ gas) :
    Hoare fork (Known CODE message 0 [] 0 [] gas state substate returnData)
      (Known CODE message 4 [0x2f5, message.value] 0 [] (gas - 5) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- From 0x05, the size of the calldata. -/
theorem segB (hgas : 11 ≤ gas) :
    Hoare fork (Known CODE message 5 [] 0 [] gas state substate returnData)
      (Known CODE message 0x0c [0x2f5, greaterThan 228#256 (BitVec.ofNat 256 message.data.size)] 0
        [] (gas - 11) state substate returnData) := by
  iterate 4 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- From 0x0d, the selector. -/
theorem segC (hfork : .shapella ≤ fork) (hgas : 20 ≤ gas) :
    Hoare fork (Known CODE message 0x0d [] 0 [] gas state substate returnData)
      (Known CODE message 0x1b [0x2f5, bitwiseXor 2029900644#256
        (bitwiseShr 224#256 (loadWord message.data 0 32))] 0 [] (gas - 20) state substate
        returnData) := by
  iterate 7 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The word of the root. -/
abbrev ROOT (message : Message fork) : U256 := loadWord message.data 4 32

/-- The word of `P`. -/
abbrev PW (message : Message fork) : U256 := loadWord message.data 36 32

/-- The word of the leaf index. -/
abbrev EW (message : Message fork) : U256 := loadWord message.data 68 32

/-- The word of `m1`. -/
abbrev M1 (message : Message fork) : U256 := loadWord message.data 132 32

/-- The word of the length of `sig`. -/
abbrev LEN (message : Message fork) : U256 := loadWord message.data 196 32

/-- From 0x1c, the words of the head and the check of their padding and of the offset. -/
theorem segD (hfork : .shapella ≤ fork) (hgas : 105 ≤ gas) :
    Hoare fork (Known CODE message 0x1c [] 0 [] gas state substate returnData)
      (Known CODE message 0x4b [0x2f5, bitwiseOr (bitwiseXor 192#256 (loadWord message.data 164 32))
        (bitwiseOr (bitwiseOr (bitwiseOr (bitwiseShl 160#256 (ROOT message))
          (bitwiseShl 160#256 (PW message))) (bitwiseShr 32#256 (EW message)))
          (bitwiseShl 64#256 (M1 message))), M1 message, EW message, PW message, ROOT message]
        0 [] (gas - 105) state substate returnData) := by
  iterate 35 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- From 0x4c, the length of `sig` and its check against `2 ^ 64`. -/
theorem segE (hfork : .shapella ≤ fork) (hgas : 18 ≤ gas) :
    Hoare fork (Known CODE message 0x4c [M1 message, EW message, PW message, ROOT message] 0 []
        gas state substate returnData)
      (Known CODE message 0x56 [0x2f5, bitwiseShr 64#256 (LEN message), LEN message, M1 message,
        EW message, PW message, ROOT message] 0 [] (gas - 18) state substate returnData) := by
  iterate 6 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- From 0x57, the check that `sig` ends inside the calldata. -/
theorem segF (hgas : 17 ≤ gas) :
    Hoare fork (Known CODE message 0x57 [LEN message, M1 message, EW message, PW message,
        ROOT message] 0 [] gas state substate returnData)
      (Known CODE message 0x60 [0x2f5, lessThan (BitVec.ofNat 256 message.data.size)
        (add 228#256 (LEN message)), LEN message, M1 message, EW message, PW message,
        ROOT message] 0 [] (gas - 17) state substate returnData) := by
  iterate 6 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- From 0x61, the check of the length of `sig`. -/
theorem segG (hgas : 9 ≤ gas) :
    Hoare fork (Known CODE message 0x61 [LEN message, M1 message, EW message, PW message,
        ROOT message] 0 [] gas state substate returnData)
      (Known CODE message 0x68 [0x2ed, bitwiseXor 2260#256 (LEN message), M1 message, EW message,
        PW message, ROOT message] 0 [] (gas - 9) state substate returnData) := by
  iterate 3 sp_stepK
  exact Triple.of_imp fun _ h => h

/-! ## The dispatcher -/

/-- The arguments of the calldata, as `decode` gives them when the checks pass. -/
abbrev args (message : Message fork) : Call :=
  ⟨(word message.data 4).take 20, (word message.data 36).take 20,
    leanXMSS.Spec.toNat (word message.data 68),
    word message.data 100 ++ (word message.data 132).take 8,
    bufferRead message.data (4 + 7 * 32) (LEN message).toNat⟩

/-- The gas of the dispatcher, from the first byte to 0x69. -/
def DISPATCH_GAS : Nat :=
  -- Each summand is the gas of one proved segment, in the order the code runs them.
  5 + 10 + 11 + 10 + 20 + 10 + 105 + 10 + 18 + 10 + 17 + 10 + 9 + 10

/-- **The dispatcher.** A call that decodes, with a signature of 2,260 bytes, reaches 0x69.

The stack then holds the words of `m1`, of the leaf index, of `P` and of the root.

A call with value, or that does not decode, reverts with no output.

A call that decodes with a signature of another length returns the word 0. -/
theorem dispatch (hfork : .shapella ≤ fork) (hn : message.data.size < 2 ^ 64)
    {ans : Option U256} (hnone : decode message.data = none ∨ message.value ≠ 0 → ans = none)
    (hfalse : message.value = 0 → decode message.data = some (args message) →
      (LEN message).toNat ≠ 2260 → ans = some 0)
    (hgas : DISPATCH_GAS + 16 ≤ gas)
    (hbody : message.value = 0 → decode message.data = some (args message) →
      (LEN message).toNat = 2260 →
      Spec fork (Known CODE message 0x69 [M1 message, EW message, PW message, ROOT message] 0 []
          (gas - DISPATCH_GAS) state substate returnData)
        (fun evm => Answer state ans evm ∧ evm.substate = substate)) :
    Spec fork (Known CODE message 0 [] 0 [] gas state substate returnData)
      (fun evm => Answer state ans evm ∧ evm.substate = substate) := by
  unfold DISPATCH_GAS at hgas hbody
  refine Spec.seq (segA (by omega)) ?_
  -- Check 1: the call carries no value.
  by_cases h1 : message.value = 0
  swap
  · rw [hnone (Or.inr h1)]
    exact checkFails hfork (Or.inl rfl) h1 (by simp) (by omega)
  refine Spec.seq (checkPasses (Or.inl rfl) h1 (by omega)) ?_
  refine Spec.seq (segB (by omega)) ?_
  -- Check 2: the calldata holds the selector and the seven words of the head.
  by_cases h2 : 4 + 7 * 32 ≤ message.data.size
  swap
  · rw [hnone (Or.inl (by rw [decode, ite_eq_right (fun h => h2 h.1)]))]
    exact checkFails hfork (Or.inr (Or.inl rfl)) (fun h => h2 ((checkSize hn).mp h)) (by simp)
      (by omega)
  refine Spec.seq (checkPasses (Or.inr (Or.inl rfl)) ((checkSize hn).mpr h2) (by omega)) ?_
  refine Spec.seq (segC hfork (by omega)) ?_
  -- Check 3: the selector is that of `verify`.
  by_cases h3 : leanXMSS.Spec.toNat (bufferRead message.data 0 4) = SELECTOR
  swap
  · rw [hnone (Or.inl (by rw [decode, ite_eq_right (fun h => h3 h.2.1)]))]
    exact checkFails hfork (Or.inr (Or.inr (Or.inl rfl))) (fun h => h3 (checkSelector.mp h)) (by simp)
      (by omega)
  refine Spec.seq (checkPasses (Or.inr (Or.inr (Or.inl rfl))) (checkSelector.mpr h3) (by omega)) ?_
  refine Spec.seq (segD hfork (by omega)) ?_
  -- Check 4: the padding of the root, `P`, the leaf index and `m1`, and the offset of `sig`.
  by_cases h4 : zeros ((word message.data 4).drop 20) ∧ zeros ((word message.data 36).drop 20) ∧
      zeros ((word message.data 68).take 28) ∧ zeros ((word message.data 132).drop 8) ∧
      leanXMSS.Spec.toNat (word message.data 164) = 0xc0
  swap
  · rw [hnone (Or.inl (by rw [decode, ite_eq_right (fun h => h4 h.2.2)]))]
    exact checkFails hfork (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      (fun h => h4 ((checkHead _).mp h)) (by simp) (by omega)
  have hhead := And.intro h2 (And.intro h3 h4)
  refine Spec.seq (checkPasses (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) ((checkHead _).mpr h4)
    (by omega)) ?_
  refine Spec.seq (segE hfork (by omega)) ?_
  -- Check 5: the length of `sig` is below `2 ^ 64`.
  have hlen := toNat_loadWord message.data 196
  by_cases h5 : (LEN message).toNat < 2 ^ 64
  swap
  · rw [hnone (Or.inl (by
      rw [decode, ite_eq_left hhead]
      dsimp only
      rw [ite_eq_right (fun h => h5 (by rw [hlen]; exact h.1))]))]
    exact checkFails hfork (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      (fun h => h5 ((checkLength _).mp h)) (by simp) (by omega)
  refine Spec.seq (checkPasses (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    ((checkLength _).mpr h5) (by omega)) ?_
  refine Spec.seq (segF (by omega)) ?_
  -- Check 6: `sig` ends at or before the end of the calldata.
  by_cases h6 : 4 + 7 * 32 + (LEN message).toNat ≤ message.data.size
  swap
  · rw [hnone (Or.inl (by
      rw [decode, ite_eq_left hhead]
      dsimp only
      rw [ite_eq_right (fun h => h6 (by rw [hlen]; exact h.2))]))]
    exact checkFails hfork (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      (fun h => h6 ((checkEnd hn h5).mp h)) (by simp) (by omega)
  have hdec : decode message.data = some (args message) := by
    rw [decode, ite_eq_left hhead]
    dsimp only
    rw [ite_eq_left (by rw [← hlen]; exact ⟨h5, h6⟩), ← hlen]
  refine Spec.seq (checkPasses (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    ((checkEnd hn h5).mpr h6) (by omega)) ?_
  refine Spec.seq (segG (by omega)) ?_
  -- Check 7: `sig` has 2,260 bytes, or the answer is the word 0.
  by_cases h7 : (LEN message).toNat = 2260
  swap
  · rw [hfalse h1 hdec h7]
    exact failsFalse hfork (Or.inl ⟨rfl, rfl⟩) (fun h => h7 ((checkSig _).mp h)) (by simp)
      (by omega)
  refine Spec.seq (checkPasses (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    ((checkSig _).mpr h7) (by omega)) ?_
  rw [show gas - 5 - 10 - 11 - 10 - 20 - 10 - 105 - 10 - 18 - 10 - 17 - 10 - 9 - 10 =
    gas - (5 + 10 + 11 + 10 + 20 + 10 + 105 + 10 + 18 + 10 + 17 + 10 + 9 + 10) by omega]
  exact hbody h1 hdec h7

end LeanXmssFv
