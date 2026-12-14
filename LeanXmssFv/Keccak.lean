module

public import LeanXmssFv.Keccak.Sponge
public import LeanXmssFv.Spec

/-!
# Keccak-256 of EthLib, of lean-xmss and of the scheme

- EthLib's and lean-xmss' Keccak-256 give the same bytes on every input.
- The scheme's Keccak-256, run over Keccak-f[1600], is lean-xmss' Keccak-256.
-/

@[expose] public section

namespace LeanXmssFv

open leanXMSS in
/-- EthLib's Keccak-256 and lean-xmss' Keccak-256 give the same 32 bytes on every input. -/
theorem keccak256_eq (data : List UInt8) :
    (EthLib.Cryptography.Hash.Keccak.keccak256 ⟨data.toArray⟩).toList =
      Keccak.digestBytes (Keccak.keccak256 data) :=
  keccak256_toList data

open OracleComp OracleSpec leanXMSS in
/-- Absorbing with permutation queries answered by Keccak-f[1600] absorbs with Keccak-f[1600]. -/
theorem simulateQ_absorbWith (first : UInt8) (n : Nat) :
    ∀ (s : Model.KeccakState) (d : List UInt8),
      simulateQ keccakF (Keccak.absorbWith Model.queryPermutation first n s d) =
        Keccak.absorbWith (m := Id) (fun s => pure (Keccak.keccakF1600 s)) first n s d := by
  induction n with
  | zero =>
    intro s d
    simp only [Keccak.absorbWith, Keccak.absorbBlockWith, Model.queryPermutation,
      simulateQ_spec_query]
    rfl
  | succ n ih =>
    intro s d
    simp only [Keccak.absorbWith, Keccak.absorbBlockWith, Model.queryPermutation, simulateQ_bind,
      simulateQ_spec_query, ih]
    rfl

open OracleComp OracleSpec leanXMSS in
/-- The scheme's Keccak-256, run over Keccak-f[1600], is lean-xmss' Keccak-256. -/
theorem run_keccak256 (data : List UInt8) :
    run (Spec.keccak256 data) = Keccak.digestBytes (Keccak.keccak256 data) := by
  simp only [run, Spec.keccak256, Keccak.keccak256With, simulateQ_map, simulateQ_bind,
    simulateQ_absorbWith, simulateQ_pure]
  rfl

end LeanXmssFv
