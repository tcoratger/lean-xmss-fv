module

public import LeanXmssFv.Body

/-!
# The deployed code answers exactly what leanXMSS accepts

- A call that decodes and carries no value returns the word 1 or 0, as the scheme accepts or not.
- Any other call reverts with no output.
- Either way, the state it ends with reads as the start state, and it keeps the substate.
-/

@[expose] public section

namespace LeanXmssFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (Answer)

/-- Gas that suffices for every call of the code to reach its answer: 19,874.

It counts only the gas that the code of the verifier uses, as two parts:

- the dispatcher, from the first byte of the code to the digest;
- the body: the digest, the digit sum, the 80 chains, the one-time key, the path and the answer.

Each part is the sum of the gas of proved segments.

- Digits that do not sum to 160 return 0 before the chains.
- The chains of digits that sum to 160 cost at most 11,080 gas: forty digits 1 and forty 3.
- The other segments cost the same gas on every path that reaches them. -/
def GAS_BOUND : Nat := DISPATCH_GAS + BODY_GAS

/-- The bound for every call, written out. -/
example : GAS_BOUND = 19874 := by decide

/-- What a call returns: whether the scheme accepts, for calldata that decodes and no value.

Nothing is a revert with no output. -/
def answer {fork : Fork} (message : Message fork) : Option U256 :=
  match decode message.data with
  | none => none
  | some call => if message.value = 0 then some (if accepts call then 1 else 0) else none

variable {fork : Fork} {message : Message fork}

/-- A signature of another length than 2,264 bytes is not accepted. -/
theorem accepts_of_length {c : Call} (h : c.sig.length ≠ 2264) : accepts c = false := by
  rw [accepts, leanXMSS.Spec.verify, ite_eq_left (Or.inr (Or.inr (by
    simpa [leanXMSS.Spec.SIG, leanXMSS.Spec.N, leanXMSS.Spec.V, leanXMSS.Spec.H] using h)))]
  exact run_pure _

/-- The leaf index, read from 4 bytes, is below `2 ^ 32`. -/
theorem toNat_EW_lt : (EW message).toNat < 2 ^ 32 := by
  rw [toNat_top4]
  have h := EthLib.Base.ByteOrder.ofBE_lt (bufferRead message.data 196 4)
  rw [bufferRead_length] at h
  rw [specToNat_eq_ofBE]
  exact h

/-- A call that decodes has no padding in the words of `P` and of `m1`. -/
theorem padding_of_decode {c : Call} (h : decode message.data = some c) :
    (PW message).toNat % 2 ^ 96 = 0 ∧ (M1 message).toNat % 2 ^ 192 = 0 := by
  rw [decode] at h
  split at h
  · next hc =>
    obtain ⟨-, -, hp, -, hm, -⟩ := hc
    simp only [word, ← wordBytes_loadWord_toList, zeros_drop _ (show 20 ≤ 32 by decide),
      zeros_drop _ (show 8 ≤ 32 by decide)] at hp hm
    exact ⟨hp, hm⟩
  · exact absurd h (by simp)

/-- **The deployed code answers what the scheme accepts.**

From Shanghai on, with calldata below `2 ^ 64` bytes and enough gas, the call returns that answer.

The state it ends with reads as the state it started from, and it keeps the substate.

It has the same accounts, storage, transient storage and codes.

The gas is EthLib's one counter, not the state gas meter of EIP-8037.

At Hegotá, EthLib does not yet specify the fork, so the statement uses its rules as written. -/
theorem answers {fork : Fork}
    -- Every fork from Shanghai: the newest opcode of the code is PUSH0.
    --
    -- From Glamsterdam, the result is about EthLib's one gas counter.
    (hfork : .shapella ≤ fork)
    -- The caller, the value, the calldata and the static flag are all left free here.
    {message : Message fork} {gas : Nat}
    {state : TransactionState} {substate : Substate} {returnData : ByteArray}
    -- No chain can pay for `2 ^ 64` bytes of calldata.
    (hdata : message.data.size < 2 ^ 64)
    -- Enough gas for the longest path through the code.
    (hgas : GAS_BOUND ≤ gas) :
    -- From the first byte of the code, the frame runs to a stop, and:
    Spec fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      -- it returns the answer, or reverts with no output, and its state reads as the start state;
      Answer state (answer message) evm ∧
      -- it keeps the substate, so it writes no log, takes no access and claims no refund.
      evm.substate = substate := by
  have hg : DISPATCH_GAS + BODY_GAS ≤ gas := hgas
  -- The empty memory of the first frame is known memory of size 0.
  refine Spec.seq (Triple.of_imp fun _ h => known_of_at_empty h) ?_
  -- Phase: the dispatcher checks the value and the calldata, then goes on to the digest.
  refine dispatch hfork hdata (fun h => ?_) (fun hv hdec hl => ?_)
    (by rw [show DISPATCH_GAS = 246 from rfl]; rw [show BODY_GAS = 19628 from rfl] at hg; omega)
    fun hv hdec hl => ?_
  · -- A call that does not decode, or that carries value, answers nothing.
    unfold answer
    rcases h with h | h
    · rw [h]
    · split
      · rfl
      · rw [ite_eq_right h]
  · -- A signature of another length is not accepted.
    unfold answer
    rw [hdec]
    dsimp only
    rw [ite_eq_left hv, accepts_of_length (by simpa [bufferRead_length] using hl)]
    rfl
  · -- A call that decodes and carries no value answers whether the scheme accepts.
    obtain ⟨hP, hm⟩ := padding_of_decode hdec
    have he := toNat_EW_lt (message := message)
    have hans : answer message = some (if gapWord (callDigest message) = 0 then
        rootWord message.data (nodeW message.data (treeW0 message) (EW message).toNat
          (leafWord message) 32) else 0) := by
      unfold answer
      rw [hdec]
      dsimp only
      rw [ite_eq_left hv, accepts_args hP hm he hl]
    rw [hans]
    -- Phase: the body returns the verdict of the scheme.
    exact body hfork he (by omega)

/-- Upstream's 19,974 for a warm call: this bound, and 100 for the warm `STATICCALL`. -/
example : GAS_BOUND + 100 = 19974 := by decide

/-- Upstream's 20,289 before a warm call: the least gas whose call forwards the bound.

The call asks for all gas, sends no value and grows no memory. -/
example : (messageCallGas .pectra 0 (2 ^ 256 - 1) 20289 0 100).subCall = GAS_BOUND ∧
    (messageCallGas .pectra 0 (2 ^ 256 - 1) 20288 0 100).subCall < GAS_BOUND := by decide

/-- Upstream's 22,789 before a cold call: the same, with 2,600 for the cold access. -/
example : (messageCallGas .pectra 0 (2 ^ 256 - 1) 22789 0 2600).subCall = GAS_BOUND ∧
    (messageCallGas .pectra 0 (2 ^ 256 - 1) 22788 0 2600).subCall < GAS_BOUND := by decide

end LeanXmssFv
