module

public import LeanXmssFv.Chains

/-!
# The one-time public key and the Merkle path

- The code hashes the 42 first bytes of the key input and the 80 chain ends.
- Each of the 32 levels hashes the node with its sibling, in the order of the bit of the index.
-/

@[expose] public section

namespace LeanXmssFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- A read of the first bytes of a read of the first bytes is a read of the first bytes. -/
theorem read_read {b : ByteArray} {m n : Nat} (hn : n ≤ m) :
    memoryReadBytes (memoryReadBytes b 0 m) 0 n = memoryReadBytes b 0 n := by
  apply ByteArray.ext
  apply Array.ext'
  rw [toList_memoryReadBytes, toList_memoryReadBytes, toList_memoryReadBytes]
  simp only [List.drop_zero, List.take_take, Nat.min_eq_left hn]

/-- The 1,642 bytes of the one-time key input, read along their two facts. -/
theorem readFacts_leaf {L E : ByteArray} {F : List (Nat × ByteArray)} (hL : L.size = 42)
    (hE : E.size = 1600) :
    readFacts ((0x11a, E) :: (0xf0, L) :: F) 0xf0 0x66a = some (L ++ E) := by
  sp_read [hL, hE]

/-- From 0x288, the code hashes the input of the one-time key and writes word 0 of the tree. -/
theorem leafHash (hfork : .shapella ≤ fork) {dg e P w0 : U256} {L E : ByteArray}
    {size gas : Nat} (hsize : 0x140 ≤ size) (hL : L.size = 42) (hE : E.size = 1600)
    (hgas : 371 ≤ gas) :
    Hoare fork (Known CODE message 0x288 [80#256, 1600#256, dg, e, P] size (chainFacts w0 e L E)
        gas state substate returnData)
      (Known CODE message 0x29b [1#256, e, keccak (L ++ E)] size
        [(0, wordBytes (bitwiseOr 131072#256 P))] (gas - 371) state substate returnData) := by
  iterate 5 sp_stepK
  refine Triple.seq (keccak256_known_read (by sp_code) (by sp_code) (readFacts_leaf hL hE)
    (by evm_mem; omega)) ?_
  rw [show keccak256Cost 1642#256 = 342 from rfl, show 656 + 1 = 657 from rfl]
  iterate 6 sp_stepK
  exact Triple.of_imp fun _ h => h.mono (by simp)

/-- The bytes of the sibling of level `lv`, from the signature. -/
abbrev sibBytes (data : ByteArray) (lv : U256) : ByteArray :=
  ⟨(bufferRead data (add 1800#256 (mul 20#256 lv)).toNat 20).toArray⟩

/-- Word 1 of the hash of level `lv`: the level, then the index of the parent of `ec`. -/
abbrev treeW1 (lv ec : U256) : U256 :=
  bitwiseOr (bitwiseShl 208#256 lv) (bitwiseShl 176#256 (bitwiseShr 1#256 ec))

/-- From 0x29b, a level writes its word 1 from the level and the index of the parent. -/
theorem levelHead (hfork : .shapella ≤ fork) {lv ec nd tw0 : U256} {size gas : Nat}
    (hsize : 0x140 ≤ size) (hgas : 37 ≤ gas) :
    Hoare fork (Known CODE message 0x29b [lv, ec, nd] size [(0, wordBytes tw0)] gas state substate
        returnData)
      (Known CODE message 0x2ac [bitwiseShr 1#256 ec, lv, ec, nd] size
        [(0x20, wordBytes (treeW1 lv ec)), (0, wordBytes tw0)] (gas - 37) state substate
        returnData) := by
  iterate 13 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- A left child: the node goes at 0x2a, the sibling at 0x3e, then the 82 bytes are hashed. -/
theorem levelMid0 (hfork : .shapella ≤ fork) {par lv ec nd tw0 w1 : U256} {size gas : Nat}
    (hb : bitwiseAnd 1#256 ec = 0) (hsize : 0x140 ≤ size) (hgas : 123 ≤ gas) :
    Hoare fork (Known CODE message 0x2ac [par, lv, ec, nd] size
        [(0x20, wordBytes w1), (0, wordBytes tw0)] gas state substate returnData)
      (Known CODE message 0x2cd [keccak (wordBytes tw0 ++ (memoryReadBytes (wordBytes w1) 0 10 ++
        (memoryReadBytes (wordBytes nd) 0 20 ++ sibBytes message.data lv))), par, lv]
        size [(0, wordBytes tw0)] (gas - 123) state substate returnData) := by
  -- The offset of the node is 0x2a and that of the sibling 0x3e.
  have hs : mul 20#256 (bitwiseAnd 1#256 ec) = 0#256 := by rw [hb]; decide
  have hx : bitwiseXor 42#256 0#256 = 42#256 := by decide
  have hy : bitwiseXor 62#256 0#256 = 62#256 := by decide
  iterate 5 sp_stepK [hs]
  iterate 4 sp_stepK [hx]
  iterate 15 sp_stepK [hy]
  exact Triple.of_imp fun _ h => h.mono (by simp)

/-- A right child: the node goes at 0x3e, the sibling at 0x2a, then the 82 bytes are hashed. -/
theorem levelMid1 (hfork : .shapella ≤ fork) {par lv ec nd tw0 w1 : U256} {size gas : Nat}
    (hb : bitwiseAnd 1#256 ec = 1) (hsize : 0x140 ≤ size) (hgas : 123 ≤ gas) :
    Hoare fork (Known CODE message 0x2ac [par, lv, ec, nd] size
        [(0x20, wordBytes w1), (0, wordBytes tw0)] gas state substate returnData)
      (Known CODE message 0x2cd [keccak (wordBytes tw0 ++ (memoryReadBytes (wordBytes w1) 0 10 ++
        (sibBytes message.data lv ++ memoryReadBytes (wordBytes nd) 0 20))), par, lv]
        size [(0, wordBytes tw0)] (gas - 123) state substate returnData) := by
  -- The offset of the node is 0x3e and that of the sibling 0x2a.
  have hs : mul 20#256 (bitwiseAnd 1#256 ec) = 20#256 := by rw [hb]; decide
  have hx : bitwiseXor 42#256 20#256 = 62#256 := by decide
  have hy : bitwiseXor 62#256 20#256 = 42#256 := by decide
  iterate 5 sp_stepK [hs]
  iterate 4 sp_stepK [hx]
  iterate 15 sp_stepK [hy]
  -- The node cut word 1 at 0x3e, then the sibling cut it at 0x2a.
  rw [read_read (by omega), read_read (by omega)]
  exact Triple.of_imp fun _ h => h.mono (by simp)

/-- The node of level `lv` from the node `nd` below it at the index `ec`, and its sibling. -/
def levelHash (data : ByteArray) (tw0 lv ec nd : U256) : U256 :=
  if bitwiseAnd 1#256 ec = 0 then
    keccak (wordBytes tw0 ++ (memoryReadBytes (wordBytes (treeW1 lv ec)) 0 10 ++
      (memoryReadBytes (wordBytes nd) 0 20 ++ sibBytes data lv)))
  else
    keccak (wordBytes tw0 ++ (memoryReadBytes (wordBytes (treeW1 lv ec)) 0 10 ++
      (sibBytes data lv ++ memoryReadBytes (wordBytes nd) 0 20)))

/-- The lowest bit of a word is 0 or 1. -/
theorem bit_cases (ec : U256) : bitwiseAnd 1#256 ec = 0 ∨ bitwiseAnd 1#256 ec = 1 := by
  rcases Nat.mod_two_eq_zero_or_one ec.toNat with h | h
  · left
    apply BitVec.eq_of_toNat_eq
    rw [toNat_bitwiseAnd, show (1#256 : U256).toNat = 1 from rfl, Nat.one_and_eq_mod_two, h]
    rfl
  · right
    apply BitVec.eq_of_toNat_eq
    rw [toNat_bitwiseAnd, show (1#256 : U256).toNat = 1 from rfl, Nat.one_and_eq_mod_two, h]
    rfl

/-- **One level** of the Merkle path hashes the node with its sibling. -/
theorem level (hfork : .shapella ≤ fork) {lv ec nd tw0 : U256} {size gas : Nat}
    (hsize : 0x140 ≤ size) (hgas : 160 ≤ gas) :
    Hoare fork (Known CODE message 0x29b [lv, ec, nd] size [(0, wordBytes tw0)] gas state substate
        returnData)
      (Known CODE message 0x2cd [levelHash message.data tw0 lv ec nd, bitwiseShr 1#256 ec, lv] size
        [(0, wordBytes tw0)] (gas - 160) state substate returnData) := by
  refine Triple.seq (levelHead hfork hsize (by omega)) ?_
  unfold levelHash
  rcases bit_cases ec with hb | hb
  · rw [ite_eq_left hb]
    refine (levelMid0 hfork hb hsize (by omega)).consequence (fun _ h => h) fun _ h => ?_
    exact Known.gas_eq (by omega) h
  · rw [ite_eq_right (by rw [hb]; decide)]
    refine (levelMid1 hfork hb hsize (by omega)).consequence (fun _ h => h) fun _ h => ?_
    exact Known.gas_eq (by omega) h

/-- After a level below the top, the code goes to the next level. -/
theorem levelNext {lv par nd : U256} {size gas : Nat} {facts : List (Nat × ByteArray)}
    (hlv : bitwiseXor 33#256 (add 1#256 lv) ≠ 0) (hgas : 31 ≤ gas) :
    Hoare fork (Known CODE message 0x2cd [nd, par, lv] size facts gas state substate returnData)
      (Known CODE message 0x29b [add 1#256 lv, par, nd] size facts (gas - 31) state substate
        returnData) := by
  iterate 8 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- After the top level, the code leaves the loop. -/
theorem levelLast {lv par nd : U256} {size gas : Nat} {facts : List (Nat × ByteArray)}
    (hlv : bitwiseXor 33#256 (add 1#256 lv) = 0) (hgas : 31 ≤ gas) :
    Hoare fork (Known CODE message 0x2cd [nd, par, lv] size facts gas state substate returnData)
      (Known CODE message 0x2d9 [add 1#256 lv, par, nd] size facts (gas - 31) state substate
        returnData) := by
  iterate 8 sp_stepK
  exact Triple.of_imp fun _ h => h

end LeanXmssFv
