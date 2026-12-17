module

public import LeanXmssFv.Dispatch
public import LeanXmssFv.Chain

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

/-- The word stored at 0x3c: its first 20 bytes are the frame, 0x00 and 18, then the context. -/
abbrev FRAMEW : U256 :=
  0x126c65616e584d53533a3136302d7631000000000000000000000000000000#256

/-- The 124 bytes of the digest: `R`, `P`, the root, the frame, `m0`, `m1` and the leaf index. -/
def preimage (R P root m0 me : U256) : ByteArray :=
  memoryReadBytes (wordBytes R) 0 20 ++ (memoryReadBytes (wordBytes P) 0 20 ++
    (memoryReadBytes (wordBytes root) 0 20 ++ (memoryReadBytes (wordBytes FRAMEW) 0 20 ++
      (wordBytes m0 ++ memoryReadBytes (wordBytes me) 0 12))))

/-- The digest of a call: the hash of its preimage. -/
abbrev digestWord (message : Message fork) (m1 e P root : U256) : U256 :=
  keccak (preimage (loadWord message.data 200 32) P root (loadWord message.data 68 32)
    (bitwiseOr (bitwiseShl 160#256 e) m1))

/-- From 0x66, the code hashes the digest. -/
theorem digest (hfork : .shapella ≤ fork) {m1 e P root : U256} (hgas : 151 ≤ gas) :
    Hoare fork (Known CODE message 0x66 [m1, e, P, root] 0 [] gas state substate returnData)
      (Known CODE message 0xa0 [digestWord message m1 e P root, e, P] 0xa0 [] (gas - 151) state
        substate returnData) := by
  iterate 29 sp_stepK
  exact Triple.of_imp fun _ h => h.mono (by simp)

/-- The digit sum less 160, as the code computes it from the digest: zero on a valid sum. -/
abbrev gapWord (d : U256) : U256 :=
  bitwiseXor 160#256 (getByte 12#256 (mul 0x101010101010101010101010101010101010101#256
    (bitwiseAnd 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f#256
      (add (bitwiseShr 4#256
        (add (bitwiseAnd (bitwiseShr 96#256 d) 0x3333333333333333333333333333333333333333#256)
          (bitwiseAnd 0x3333333333333333333333333333333333333333#256
            (bitwiseShr 2#256 (bitwiseShr 96#256 d)))))
      (add (bitwiseAnd (bitwiseShr 96#256 d) 0x3333333333333333333333333333333333333333#256)
        (bitwiseAnd 0x3333333333333333333333333333333333333333#256
          (bitwiseShr 2#256 (bitwiseShr 96#256 d))))))))

/-- From 0xa0, the code computes the gap of the digest. -/
theorem codeword (hfork : .shapella ≤ fork) {d e P : U256} (hgas : 77 ≤ gas) :
    Hoare fork (Known CODE message 0xa0 [d, e, P] 0xa0 [] gas state substate returnData)
      (Known CODE message 0xfc [0x2e9, gapWord d, d, e, P] 0xa0 [] (gas - 77) state substate
        returnData) := by
  iterate 25 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- From 0xfd, the code writes words 0 and 1 of the three buffers and of the key input. -/
theorem setup (hfork : .shapella ≤ fork) {d e P : U256} (hgas : 138 ≤ gas) :
    Hoare fork (Known CODE message 0xfd [d, e, P] 0xa0 [] gas state substate returnData)
      (Known CODE message 0x138 [0, 0, d, e, P] 0x140
        [(0xf0, wordBytes (bitwiseOr 65536#256 (chainW0 P e))), (0x110, wordBytes (eLo e)),
          (0xc0, wordBytes (eLo e)), (0xa0, wordBytes (chainW0 P e)),
          (0x70, wordBytes (posWord 1 e)), (0x50, wordBytes (chainW0 P e)),
          (0x20, wordBytes (posWord 2 e)), (0, wordBytes (chainW0 P e))]
        (gas - 138) state substate returnData) := by
  iterate 10 sp_stepK
  iterate 10 sp_stepK
  iterate 10 sp_stepK
  iterate 10 sp_stepK
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

end LeanXmssFv
