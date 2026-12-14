module

public import LeanXmssFv.Code
public import EthLib.Execution.Proofs.Evm.Logic.Known
public import EthLib.Execution.Proofs.Evm.Logic.Steps
public import EthLib.Execution.Proofs.Evm.Instructions.Bitwise

/-!
# Steps over the code

- The tactics run one opcode of the code, over frames that know ranges of memory.
- A jump reads its destination from one list, checked once by the kernel.
- A write that fits in memory keeps its size, so the size may be a variable.
-/

@[expose] public section

namespace LeanXmssFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open GasCosts
open NatCode (natByte)

/-! ## Jump destinations -/

/-- The valid jump destinations of the code, in order. -/
def CODE_DESTS : List Nat :=
  [0x13b, 0x172, 0x17f, 0x18b, 0x1bf, 0x1cc, 0x1d8, 0x20c, 0x219, 0x225, 0x259, 0x266, 0x272,
    0x29f, 0x2ed, 0x2f5]

/-- The walk along the opcodes lists exactly these destinations. -/
theorem jumpDests_code : NatCode.jumpDests CODE_NUMBER CODE_SIZE = CODE_DESTS := by
  decide +kernel

/-- A listed position is a valid jump destination of the code. -/
theorem valid_dest {d : Nat} (h : d ∈ CODE_DESTS) :
    isValidJumpDest (validJumpDestinations CODE) d = true := by
  rw [CODE, NatCode.isValidJumpDest_ofNat_iff, jumpDests_code]
  exact h

/-! ## Blocks of the code at any position -/

/-- The code holds `bytes` from `pc`. -/
def CodeAt (pc : Nat) (bytes : List UInt8) : Prop :=
  pc + bytes.length ≤ CODE_SIZE ∧
    ∀ i < bytes.length, natByte CODE_NUMBER CODE_SIZE (pc + i) = bytes.getD i 0

instance (pc : Nat) (bytes : List UInt8) : Decidable (CodeAt pc bytes) := by
  unfold CodeAt; infer_instance

namespace CodeAt

variable {pc k n : Nat} {bytes : List UInt8}

/-- The size of the code. -/
theorem size_code : CODE.size = CODE_SIZE := NatCode.size_ofNat _ _

/-- A position of the block lies inside the code. -/
theorem lt (h : CodeAt pc bytes) (hk : k < bytes.length) : pc + k < CODE.size := by
  rw [size_code]; have := h.1; omega

/-- The code holds the byte of the block at each of its positions. -/
theorem get (h : CodeAt pc bytes) (hk : k < bytes.length) (hl : pc + k < CODE.size) :
    CODE[pc + k] = bytes.getD k 0 := by
  exact (NatCode.getElem_ofNat _ _ _ _).trans (h.2 k hk)

/-- The data of a PUSH of the block is the number of its bytes in the block. -/
theorem push (h : CodeAt pc bytes) (hk : k + n < bytes.length) :
    pushData CODE (pc + k) n =
      BitVec.ofNat 256 (EthLib.Base.ByteOrder.ofBE
        ((List.range n).map fun j => bytes.getD (k + 1 + j) 0)) := by
  unfold pushData
  rw [bufferRead_eq]
  refine congrArg (fun l => BitVec.ofNat 256 (EthLib.Base.ByteOrder.ofBE l)) ?_
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  refine (NatCode.byteAtOrZero_ofNat _ _ _).trans ?_
  rw [show pc + k + 1 + j = pc + (k + 1 + j) by omega]
  exact h.2 _ (by omega)

/-- A block of two parts holds its first part. -/
theorem left {more : List UInt8} (h : CodeAt pc (bytes ++ more)) : CodeAt pc bytes := by
  refine ⟨by have := h.1; simp at this; omega, fun i hi => ?_⟩
  have := h.2 i (by simp; omega)
  rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
    ← List.getD_eq_getElem?_getD] at this

/-- A block of two parts holds its second part after the first. -/
theorem right {more : List UInt8} (h : CodeAt pc (bytes ++ more)) :
    CodeAt (pc + bytes.length) more := by
  refine ⟨by have := h.1; simp at this; omega, fun i hi => ?_⟩
  have := h.2 (bytes.length + i) (by simp; omega)
  rwa [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    ← List.getD_eq_getElem?_getD, ← Nat.add_assoc] at this

/-- A block at a position equal to another is at that position. -/
theorem of_pc {pc' : Nat} (h : CodeAt pc bytes) (e : pc = pc') : CodeAt pc' bytes := e ▸ h

end CodeAt

/-! ## Writes that fit in memory -/

variable {fork : Fork} {code : ByteArray} {message : Message fork} {pc : Nat}
  {size : Nat} {facts : List (Nat × ByteArray)} {gas : Nat}
  {state : EthLib.Execution.State.TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-- MSTORE inside memory keeps its size and pays 3. -/
theorem mstore_known_fit {start value : U256} {rest : List U256} (hlt : pc < code.size)
    (hbyte : code[pc] = 0x52) (hfit : start.toNat + 32 ≤ size) (hgas : 3 ≤ gas) :
    Hoare fork (Known code message pc (start :: value :: rest) size facts gas state substate
        returnData)
      (Known code message (pc + 1) rest size
        ((start.toNat, wordBytes value) :: keep start.toNat 32 facts)
        (gas - 3) state substate returnData) := by
  have hz : extendMemory size [(start, 32)] = ⟨0, 0⟩ := extendMemory_of_le (by simpa using hfit)
  have h := mstore_known (fork := fork) (code := code) (message := message) (size := size)
    (facts := facts) (gas := gas) (state := state) (substate := substate)
    (returnData := returnData) (start := start) (value := value) (rest := rest) hlt hbyte
    (by rw [hz]; exact hgas)
  rw [hz] at h
  simpa using h

/-- MSTORE8 inside memory keeps its size and pays 3. -/
theorem mstore8_known_fit {start value : U256} {rest : List U256} (hlt : pc < code.size)
    (hbyte : code[pc] = 0x53) (hfit : start.toNat + 1 ≤ size) (hgas : 3 ≤ gas) :
    Hoare fork (Known code message pc (start :: value :: rest) size facts gas state substate
        returnData)
      (Known code message (pc + 1) rest size
        ((start.toNat, ⟨#[UInt8.ofNat value.toNat]⟩) :: keep start.toNat 1 facts)
        (gas - 3) state substate returnData) := by
  have hz : extendMemory size [(start, 1)] = ⟨0, 0⟩ := extendMemory_of_le (by simpa using hfit)
  have h := mstore8_known (fork := fork) (code := code) (message := message) (size := size)
    (facts := facts) (gas := gas) (state := state) (substate := substate)
    (returnData := returnData) (start := start) (value := value) (rest := rest) hlt hbyte
    (by rw [hz]; exact hgas)
  rw [hz] at h
  simpa using h

/-- CALLDATACOPY of some bytes inside memory keeps its size, and pays 3 and 3 a word. -/
theorem calldatacopy_known_fit {start offset length : U256} {rest : List U256}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x37) (hz : length ≠ 0)
    (hfit : start.toNat + length.toNat ≤ size)
    (hgas : 3 + 3 * wordCount length.toNat ≤ gas) :
    Hoare fork (Known code message pc (start :: offset :: length :: rest) size facts gas state
        substate returnData)
      (Known code message (pc + 1) rest size
        ((start.toNat, ⟨(bufferRead message.data offset.toNat length.toNat).toArray⟩) ::
          keep start.toNat length.toNat facts)
        (gas - (3 + 3 * wordCount length.toNat)) state substate returnData) := by
  have h0 : extendMemory size [(start, length)] = ⟨0, 0⟩ := extendMemory_of_le hfit
  have h := calldatacopy_known (fork := fork) (code := code) (message := message) (size := size)
    (facts := facts) (gas := gas) (state := state) (substate := substate)
    (returnData := returnData) (start := start) (offset := offset) (length := length)
    (rest := rest) hlt hbyte hz (by rw [h0]; simpa using hgas)
  rw [h0] at h
  simpa using h

/-! ## Facts of memory -/

/-- The facts apart from a range are what a write to it keeps. -/
theorem flatMap_outside {F : List (Nat × ByteArray)} {s l : Nat}
    (h : ∀ f ∈ F, Apart s l f = true) : F.flatMap (outside s l) = F := by
  induction F with
  | nil => rfl
  | cons f F ih =>
    rw [List.flatMap_cons, ih fun g hg => h g (List.mem_cons_of_mem _ hg)]
    simp [outside, h f List.mem_cons_self]

/-- A fact apart from a range is apart from a smaller range in it. -/
theorem Apart.mono {s l s' l' : Nat} {f : Nat × ByteArray} (h : Apart s l f = true)
    (h1 : s ≤ s') (h2 : s' + l' ≤ s + l) : Apart s' l' f = true := by
  simp only [Apart, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  omega

/-- A frame of some size knows that no bytes lie at a position within it. -/
theorem known_addEmpty {code : ByteArray} {pc : Nat} {stack : List U256} {size : Nat}
    {facts : List (Nat × ByteArray)} {gas : Nat} {evm : Evm fork Nat} {s : Nat}
    (h : Known code message pc stack size facts gas state substate returnData evm)
    (hs : s ≤ size) :
    Known code message pc stack size ((s, .empty) :: facts) gas state substate returnData evm :=
  ⟨h.1, h.2.1, h.2.2.1, fun fact hf => by
    rcases List.mem_cons.mp hf with rfl | hf
    · exact holds_empty (by rw [h.2.1]; exact hs)
    · exact h.2.2.2 fact hf⟩

/-! ## The stepping tactics -/

open Lean.Parser.Tactic

/-- Proves that a jump destination is valid, from a hypothesis or from the list of destinations. -/
syntax "sp_dest" : tactic

macro_rules
  | `(tactic| sp_dest) => `(tactic| first
      | (simp only [BitVec.reduceToNat]; exact valid_dest (by decide))
      | with_reducible assumption)

/-- A fact about the code at a known position. -/
syntax "sp_code" : tactic

macro_rules
  | `(tactic| sp_code) => `(tactic| evm_code [CODE, CODE_NUMBER, CODE_SIZE])

/-- Proves that the condition of a JUMPI is zero or not, by evaluation or by the rules `ls`. -/
syntax "sp_cond" " [" simpLemma,* "]" : tactic

macro_rules
  | `(tactic| sp_cond [$ls,*]) =>
    `(tactic| first | evm_decide | with_reducible assumption | (simp only [$ls,*]; done))

/-- A jump of the code, over exact frames, then the rewrite rules `ls`. -/
syntax "sp_jump" (" [" simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| sp_jump) => `(tactic| sp_jump [])
  | `(tactic| sp_jump [$ls,*]) => `(tactic| ((try unfold Spec) <;> (first
      | (refine' Triple.seq (jump ?lt ?op ?gas ?dest) ?next
         case lt => sp_code
         case op => sp_code
         case gas => evm_gas
         case dest => sp_dest)
      | (refine' Triple.seq (jumpi_taken ?lt ?op ?gas ?nz ?dest) ?next
         case lt => sp_code
         case op => sp_code
         case gas => evm_gas
         case nz => sp_cond [$ls,*]
         case dest => sp_dest)
      | (refine' Triple.seq (jumpi_of_eq_zero ?lt ?op ?gas ?zero) ?next
         case lt => sp_code
         case op => sp_code
         case gas => evm_gas
         case zero => sp_cond [$ls,*])) <;> evm_tidy))

/-- Proves that a read along the facts of a frame gives some bytes, with their sizes in `ls`. -/
syntax "sp_read" " [" simpLemma,* "]" : tactic

macro_rules
  -- Each unfolding reads one piece, and a fact of the right size is read whole.
  | `(tactic| sp_read [$ls,*]) => `(tactic| repeat (rw [readFacts]; simp only [List.find?_cons,
      decide_true, decide_false, Bool.and_true, Bool.and_false, size_wordBytes,
      memoryReadBytes_of_size, Nat.zero_add, Nat.min_def, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte, Option.map_some, Nat.sub_zero,
      Nat.sub_self, $ls,*]))

/-- MSTORE, MSTORE8 or CALLDATACOPY inside memory, with the bytes of the code in `cs`. -/
syntax "sp_write" " [" simpLemma,* "]" : tactic

macro_rules
  | `(tactic| sp_write [$cs,*]) => `(tactic| first
      | (refine' Triple.seq (mstore_known_fit ?lt ?op ?fit ?gas) ?next
         case lt => evm_code [$cs,*]
         case op => evm_code [$cs,*]
         case fit => (simp only [BitVec.reduceToNat]; evm_omega)
         case gas => evm_gas)
      | (refine' Triple.seq (mstore8_known_fit ?lt ?op ?fit ?gas) ?next
         case lt => evm_code [$cs,*]
         case op => evm_code [$cs,*]
         case fit => (simp only [BitVec.reduceToNat]; evm_omega)
         case gas => evm_gas)
      | (refine' Triple.seq (calldatacopy_known_fit ?lt ?op ?nz ?fit ?gas) ?next
         case lt => evm_code [$cs,*]
         case op => evm_code [$cs,*]
         case nz => evm_decide
         case fit => (simp only [BitVec.reduceToNat]; evm_omega)
         case gas => (evm_mem <;> evm_gas)))

/-- One step over frames that know ranges of memory, then the rewrite rules `ls`.

- A write that fits in memory keeps its size, bounded by linear arithmetic.
- With `at`, the step is in a block at any position, whose bytes `ls` also gives.
- Without it, the step is at a known position of the code, and may be a jump. -/
syntax "sp_stepK" (" at")? (" [" simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| sp_stepK) => `(tactic| sp_stepK [])
  | `(tactic| sp_stepK at [$ls,*]) => `(tactic| ((first
      | sp_write [$ls,*]
      | evm_stepK [$ls,*]) <;> evm_tidyK <;> (try simp only [$ls,*])))
  | `(tactic| sp_stepK [$ls,*]) => `(tactic| ((first
      | (refine' Triple.seq (Known.of_at fun _ => ?step) ?next
         case step => (sp_jump [$ls,*]) <;> exact Triple.of_imp fun _ h => h)
      | sp_write [CODE, CODE_NUMBER, CODE_SIZE]
      | evm_stepK [CODE, CODE_NUMBER, CODE_SIZE]) <;> evm_tidyK <;> (try simp only [$ls,*])))

end LeanXmssFv
