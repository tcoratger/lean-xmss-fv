module

public import LeanXmssFv.Pass

/-!
# The 80 chains and their gas

- The 20 passes store the 80 chain ends, from 0x11a.
- Their gas is at most 12,580 on every digest whose 80 digits sum to 160.
-/

@[expose] public section

namespace LeanXmssFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- Where the code is after `n` passes: at the start of the next one, or after the loop. -/
def loopPc (n : Nat) : Nat := if n < 20 then 0x138 else 0x288

/-- The gas of the first `n` passes. -/
def passesGas (dg : U256) : Nat → Nat
  | 0 => 0
  | n + 1 => passesGas dg n + passGas dg n

/-- **The first `n` passes** store the ends of the first `4 n` chains. -/
theorem passes (hfork : .shapella ≤ fork) {dg e P w0 : U256} {L : ByteArray} (hL : L.size = 42) :
    ∀ n, n ≤ 20 → ∀ budget, passesGas dg n ≤ budget →
      Hoare fork (Grown CODE message 0x138 [0, 0, dg, e, P] 0x140 CHAIN_TOP
          (chainFacts w0 e L (ends message w0 e dg 0)) budget state substate returnData)
        (Grown CODE message (loopPc n) [BitVec.ofNat 256 (4 * n), BitVec.ofNat 256 (80 * n), dg, e,
          P] 0x140 CHAIN_TOP (chainFacts w0 e L (ends message w0 e dg (4 * n)))
          (budget - passesGas dg n) state substate returnData)
  | 0, _, _, _ => Triple.of_imp fun _ h => h
  | n + 1, hn, budget, hb => by
    have ih := passes (w0 := w0) (dg := dg) (e := e) (P := P) hfork hL n (by omega) budget
      (by simp only [passesGas] at hb; omega)
    have hp := pass (message := message) (state := state) (substate := substate)
      (returnData := returnData) (w0 := w0) hfork (p := n) (by omega) (dg := dg) (e := e) (P := P)
      hL (budget := budget - passesGas dg n) (by simp only [passesGas] at hb; omega)
    rw [show loopPc n = 0x138 by unfold loopPc; rw [ite_eq_left (by omega)]] at ih
    refine Triple.seq ih ?_
    rw [show loopPc (n + 1) = passEnd n from rfl,
      show budget - passesGas dg (n + 1) = budget - passesGas dg n - passGas dg n by
        simp only [passesGas]; omega]
    exact hp

/-! ## The gas of the chains -/

/-- The first `n` passes cost 75 gas a pass and the gas of the chains of their `4 n` digits. -/
theorem passesGas_eq (dg : U256) : ∀ n, passesGas dg n =
    75 * n + ((List.range (4 * n)).map fun i => chainGas (digitAt dg i)).sum
  | 0 => rfl
  | n + 1 => by
    rw [passesGas, passesGas_eq dg n, passGas, show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by omega]
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    omega

/-- Each digit costs at most the line through the digits 1 and 3. -/
theorem chainGas_line : ∀ d, d < 4 → 2 * chainGas d + 171 * d ≤ 619 := by
  decide

/-- Digits below 4 cost at most the line, summed over the digits. -/
theorem chains_line : ∀ L : List Nat, (∀ d ∈ L, d < 4) →
    2 * (L.map chainGas).sum + 171 * L.sum ≤ 619 * L.length
  | [], _ => by simp
  | d :: L, h => by
    have ih := chains_line L fun x hx => h x (List.mem_cons_of_mem d hx)
    have hd := chainGas_line d (h d List.mem_cons_self)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- The 80 chains of digits below 4 that sum to 160 cost at most 11,080 gas.

The bound is reached: by forty digits 1 and forty digits 3. -/
theorem chains_le_of_sum {L : List Nat} (hlen : L.length = 80) (hd : ∀ d ∈ L, d < 4)
    (hs : L.sum = 160) : (L.map chainGas).sum ≤ 11080 := by
  have h := chains_line L hd
  rw [hs, hlen] at h
  omega

/-- A bound on the gas of the 20 passes: 75 gas a pass and 11,080 for the chains. -/
def PASSES_GAS : Nat := 75 * 20 + 11080

/-- The gas of the 20 passes is at most the bound when the 80 digits sum to 160. -/
theorem passesGas_le {dg : U256}
    (h : ((List.range 80).map fun i => digitAt dg i).sum = 160) :
    passesGas dg 20 ≤ PASSES_GAS := by
  rw [passesGas_eq, PASSES_GAS]
  have := chains_le_of_sum (L := (List.range 80).map fun i => digitAt dg i) (by simp)
    (fun d hd => by
      simp only [List.mem_map] at hd
      obtain ⟨i, _, rfl⟩ := hd
      exact Nat.mod_lt _ (by decide)) h
  rw [List.map_map] at this
  exact Nat.add_le_add_left this _

end LeanXmssFv
