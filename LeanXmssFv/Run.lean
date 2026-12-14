module

public import LeanXmssFv.Bytes
public import LeanXmssFv.Keccak
public import EthLib.Execution.Evm.Instructions.Keccak

/-!
# Computations of the scheme, run over Keccak-f[1600]

- The hashes of the scheme are those that KECCAK256 pushes.
-/

@[expose] public section

namespace LeanXmssFv

open EthLib.Execution.Evm
open leanXMSS

/-- Running a bind runs the computation, then the continuation on its value. -/
theorem run_bind {α β : Type} (x : Spec.Perm α) (f : α → Spec.Perm β) :
    run (x >>= f) = run (f (run x)) := by
  simp only [run, simulateQ_bind]
  rfl

/-- Running a map maps the value. -/
theorem run_map {α β : Type} (x : Spec.Perm α) (f : α → β) :
    run (f <$> x) = f (run x) := by
  simp only [run, simulateQ_map]
  rfl

/-- Running a pure computation gives its value. -/
theorem run_pure {α : Type} (a : α) : run (pure a : Spec.Perm α) = a := by
  simp only [run, simulateQ_pure]
  rfl

/-- The tweakable hash, run: the first 20 bytes of Keccak-256. -/
theorem run_th (P a x : List UInt8) :
    run (Spec.th P a x) = (run (Spec.keccak256 (P ++ a ++ x))).take Spec.N := by
  rw [Spec.th, run_map]

/-- The bytes of the word pushed by KECCAK256 are the scheme's Keccak-256 of the bytes hashed. -/
theorem wordBytes_keccak (B : ByteArray) :
    (wordBytes (keccak B)).data.toList = run (Spec.keccak256 B.data.toList) := by
  rw [run_keccak256, ← keccak256_eq]
  simp only [wordBytes, keccak]
  exact congrArg (fun x => x.toArray.toList)
    (EthLib.Base.U256.toBeBytes_fromBeBytes (EthLib.Cryptography.Hash.Keccak.keccak256 B))

/-- The tweakable hash, run, is the first 20 bytes of the word of KECCAK256 on its input. -/
theorem run_th_keccak {P a x : List UInt8} {B : ByteArray} (h : B.data.toList = P ++ a ++ x) :
    run (Spec.th P a x) = (wordBytes (keccak B)).data.toList.take 20 := by
  rw [run_th, wordBytes_keccak, h]
  rfl

/-- Running a map over a list runs each computation in turn. -/
theorem run_mapM {α β : Type} (f : α → Spec.Perm β) : ∀ L : List α,
    run (L.mapM f) = L.map fun a => run (f a)
  | [] => by simp [run_pure]
  | a :: L => by
    rw [List.mapM_cons, run_bind, run_bind, run_mapM f L, run_pure]
    rfl

end LeanXmssFv
