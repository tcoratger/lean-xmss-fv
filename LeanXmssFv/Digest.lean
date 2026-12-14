module

public import LeanXmssFv.Dispatch

/-!
# The digest and the sum of its digits

- The code hashes `R`, `P`, the root, the frame, the message and the leaf index.
- It returns 0 unless the 80 digits of the digest sum to 160.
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

/-- The word stored at 0x3c: its first 20 bytes are the frame, 0x00 and 18 then the context. -/
abbrev FRAMEW : U256 :=
  32551368986763244140396013343906611626341888634289011867852760835501850624#256

/-- The 124 bytes of the digest: `R`, `P`, the root, the frame, `m0`, `m1` and the leaf index. -/
def preimage (R P root m0 me : U256) : ByteArray :=
  memoryReadBytes (wordBytes R) 0 20 ++ (memoryReadBytes (wordBytes P) 0 20 ++
    (memoryReadBytes (wordBytes root) 0 20 ++ (memoryReadBytes (wordBytes FRAMEW) 0 20 ++
      (wordBytes m0 ++ memoryReadBytes (wordBytes me) 0 12))))

/-- The digest of a call: the hash of its preimage. -/
abbrev digestWord (message : Message fork) (m1 e P root : U256) : U256 :=
  keccak (preimage (loadWord message.data 228 32) P root (loadWord message.data 100 32)
    (bitwiseOr (bitwiseShl 160#256 e) m1))

/-- From 0x69, the code hashes the digest. -/
theorem digest (hfork : .shapella ≤ fork) {m1 e P root : U256} (hgas : 151 ≤ gas) :
    Hoare fork (Known CODE message 0x69 [m1, e, P, root] 0 [] gas state substate returnData)
      (Known CODE message 0xa3 [digestWord message m1 e P root, e, P] 0xa0 [] (gas - 151) state
        substate returnData) := by
  iterate 29 sp_stepK
  exact Triple.of_imp fun _ h => h.mono (by simp)

/-- The digit sum less 160, as the code computes it from the digest: zero on a valid sum. -/
abbrev gapWord (d : U256) : U256 :=
  bitwiseXor 160#256 (getByte 12#256 (mul 5731378969925109483151705226338364782964441345#256
    (bitwiseAnd 85970684548876642247275578395075471744466620175#256
      (add (bitwiseShr 4#256
        (add (bitwiseAnd (bitwiseShr 96#256 d) 292300327466180583640736966543256603931186508595#256)
          (bitwiseAnd 292300327466180583640736966543256603931186508595#256
            (bitwiseShr 2#256 (bitwiseShr 96#256 d)))))
      (add (bitwiseAnd (bitwiseShr 96#256 d) 292300327466180583640736966543256603931186508595#256)
        (bitwiseAnd 292300327466180583640736966543256603931186508595#256
          (bitwiseShr 2#256 (bitwiseShr 96#256 d))))))))

/-- From 0xa3, the code computes the gap of the digest. -/
theorem codeword (hfork : .shapella ≤ fork) {d e P : U256} (hgas : 77 ≤ gas) :
    Hoare fork (Known CODE message 0xa3 [d, e, P] 0xa0 [] gas state substate returnData)
      (Known CODE message 0xff [0x2ed, gapWord d, d, e, P] 0xa0 [] (gas - 77) state substate
        returnData) := by
  iterate 25 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- Word 0 of the chain buffers: `P`, then the high 16 bits of the leaf index. -/
abbrev chainW0 (P e : U256) : U256 := bitwiseOr P (bitwiseShr 16#256 e)

/-- The low 16 bits of the leaf index, in the high 2 bytes of a word. -/
abbrev eLo (e : U256) : U256 := bitwiseShl 240#256 e

theorem setup (hfork : .shapella ≤ fork) {d e P : U256} (hgas : 138 ≤ gas) :
    Hoare fork (Known CODE message 0x100 [d, e, P] 0xa0 [] gas state substate returnData)
      (Known CODE message 0x13b [0, 0, d, e, P] 0x140
        [(0xf0, wordBytes (bitwiseOr 65536#256 (chainW0 P e))), (0x110, wordBytes (eLo e)),
          (0xc0, wordBytes (eLo e)), (0xa0, wordBytes (chainW0 P e)),
          (0x70, wordBytes (bitwiseOr 95780971304118053647396689196894323976171195136475136#256
            (eLo e))), (0x50, wordBytes (chainW0 P e)),
          (0x20, wordBytes (bitwiseOr 191561942608236107294793378393788647952342390272950272#256
            (eLo e))), (0, wordBytes (chainW0 P e))]
        (gas - 138) state substate returnData) := by
  iterate 10 sp_stepK
  iterate 10 sp_stepK
  iterate 10 sp_stepK
  iterate 10 sp_stepK
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

end LeanXmssFv
