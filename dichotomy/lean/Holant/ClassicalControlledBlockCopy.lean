import Holant.ClassicalControlledClasp
import Holant.ClassicalTerminalLineExhaustion

/-! Recover every normalized matched branch's line-copy gate using one
history-controlled physical construction. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Conditional Display MatchedSpace
  Channel.Filtration.ReplayOp
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D X Y : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {G : Bundle C} {S : Set (Gate G D)} {P : Placement C D X} {Q : Placement C D Y}
  (H : Physical S) (h : History S)

def branchCount (model : Option (Channel.Blocks X Y)) : ℕ :=
  model.elim 0 (fun B => B.n)

def branchLine (model : Option (Channel.Blocks X Y)) : Fin (branchCount model) → Op X :=
  match model with
  | none => Fin.elim0
  | some B => MatchedSpace.block B

def branchWeight (model : Option (Channel.Blocks X Y)) : Fin (branchCount model) → ℂ :=
  match model with
  | none => Fin.elim0
  | some B => fun i => (Pauli.Replay.mass B i) ^ 2

def branchNormalized (model : Option (Channel.Blocks X Y)) : Op (X × Y) :=
  model.elim 0 Channel.Filtration.ReplayOp.normalized

def branchRho (model : Option (Channel.Blocks X Y)) : Op (X × Y) :=
  model.elim 0 Channel.Blocks.rho

omit [DecidableEq X] [DecidableEq Y] in
theorem branchRho_positive (model : Option (Channel.Blocks X Y)) :
    (branchRho model).PosSemidef := by
  cases model with
  | none => exact Matrix.PosSemidef.zero
  | some B => exact B.rho_pos

theorem branchNormalized_left (model : Option (Channel.Blocks X Y)) :
    (powerAt (Channel.left_pos (branchRho_positive model)) (-1) ⊗ₖ (1 : Op Y)) * branchRho model =
      branchNormalized model := by
  cases model with
  | none => simp [branchRho,branchNormalized]
  | some B =>
    have inv : powerAt (Channel.left_pos (branchRho_positive (some B))) (-1) =
        B.L.diagonal (B.leftWeight)⁻¹ := by
      have result := Display.diag_inv (Center.atoms B) (History.left_weight B)
      exact (History.power_eq _ (Display.diag_pos (Center.atoms B)
        (fun i => (History.left_weight B i).le)) B.left_rho (-1)).trans result
    rw [inv]
    rfl

include H in
/-- The left-edge inverse is taken in one controlled operation, including
zero branches, and produces the normalized matched models. -/
theorem branch_normalize_left (model : h.J → Option (Channel.Blocks X Y))
    (gate : h.Controls (P.pair Q) (fun j => branchRho (model j))) :
    h.Controls (P.pair Q) (fun j => branchNormalized (model j)) := by
  have leftGate := controls_left h gate
  have leftPositive (j : h.J) : (Channel.left (branchRho (model j))).PosSemidef :=
    Channel.left_pos (branchRho_positive (model j))
  have inverse : h.Controls P (fun j => powerAt (leftPositive j) (-1)) :=
    Conditional.powered H h.code.sectors leftPositive leftGate (-1)
  have product := controls_mul h (controls_pair H h inverse (controls_one H h Q)) gate
  have equal (j : h.J) :
      (powerAt (leftPositive j) (-1) ⊗ₖ (1 : Op Y)) * branchRho (model j) =
        branchNormalized (model j) := by
    exact branchNormalized_left (model j)
  simpa only [equal] using product

omit [DecidableEq X] [DecidableEq Y] in
theorem branchLine_sectors (model : Option (Channel.Blocks X Y)) : Sectors (branchLine model) := by
  cases model with
  | none =>
    constructor <;> intro i <;> exact Fin.elim0 i
  | some B => exact Center.sector_list B

omit [DecidableEq X] [DecidableEq Y] in
theorem branchWeight_positive (model : Option (Channel.Blocks X Y))
    (i : Fin (branchCount model)) : 0 < branchWeight model i := by
  cases model with
  | none => exact Fin.elim0 i
  | some B => exact pow_pos (History.mass_positive B i) 2

theorem branchLine_recovery (model : Option (Channel.Blocks X Y)) :
    ∃ hp : (Channel.Filtration.ReplayOp.clasp (branchNormalized model) (branchNormalized model) *
      Channel.Filtration.ReplayOp.clasp (branchNormalized model) (branchNormalized model)).PosSemidef,
      powerAt hp 0 = Register.control (branchLine model) (branchLine model) := by
  cases model with
  | none =>
    let N : Option (Channel.Blocks X Y) := none
    let T := clasp (branchNormalized N) (branchNormalized N)
    have zero : T = 0 := by
      ext x y
      simp [T,N,branchNormalized,clasp]
    have eq : T * T = 0 := by rw [zero,Matrix.zero_mul]
    have hp : (T * T).PosSemidef := by rw [eq]; exact Matrix.PosSemidef.zero
    have support : SupportOf (T * T) (0 : Op (X × X)) := by
      rw [eq]
      exact ⟨by simp,by simp,fun _ _ => by simp⟩
    refine ⟨hp,?_⟩
    change powerAt hp 0 = _
    rw [← support.eq_powerAt hp]
    change 0 = Register.control (Fin.elim0 : Fin 0 → Op X) (Fin.elim0 : Fin 0 → Op X)
    simp [Register.control]
  | some B =>
    have weights (i : Fin B.n) : 0 < (Pauli.Replay.mass B i) ^ 2 :=
      pow_pos (History.mass_positive B i) 2
    let T := clasp (Channel.Filtration.ReplayOp.normalized B)
      (Channel.Filtration.ReplayOp.normalized B)
    have eq : T * T = Display.diag (Channel.Filtration.ReplayOp.paired B)
        (fun i => Pauli.Replay.mass B i ^ 2) := by
      unfold T
      rw [clasp_normalized,measured_square]
      rfl
    have positive := diag_pos (History.paired_sectors B) (fun i => (weights i).le)
    have hp : (T * T).PosSemidef := by rw [eq]; exact positive
    refine ⟨hp,?_⟩
    change powerAt hp 0 = Register.control (MatchedSpace.block B) (MatchedSpace.block B)
    rw [History.power_eq hp positive eq 0,Display.diag_zero (History.paired_sectors B) weights,
      Display.diag_one]
    rfl

include H in
theorem branch_copy_from_normalized (model : h.J → Option (Channel.Blocks X Y))
    (gate : h.Controls (P.pair Q) (fun j => branchNormalized (model j))) :
    h.Controls (P.pair P)
      (fun j => Register.control (branchLine (model j)) (branchLine (model j))) := by
  have claspGate := controls_clasp H h gate gate
  have square := controls_mul h claspGate claspGate
  choose positive formula using fun j => branchLine_recovery (model j)
  have power : h.Controls (P.pair P) (fun j => powerAt (positive j) 0) :=
    Conditional.powered H h.code.sectors positive square 0
  rw [funext formula] at power
  exact power

include H in
/-- Recover all branch line systems from one positive controlled gate.
The zero branches contribute no line labels. -/
theorem copy_of_matched_branches (W : h.J → Op (X × Y))
    (positive : ∀ j,(W j).PosSemidef)
    (gate : h.Controls (P.pair Q) W)
    (models : ∀ j,W j = 0 ∨ ∃ (c : ℂ) (B : Channel.Blocks X Y),c ≠ 0 ∧ B.rho = c • W j) :
    ∃ model : h.J → Option (Channel.Blocks X Y),
      h.Controls (P.pair P)
        (fun j => Register.control (branchLine (model j)) (branchLine (model j))) ∧
      (∀ j,Sectors (branchLine (model j))) ∧
      ∀ j,branchRho (model j) = (trace (W j))⁻¹ • W j := by
  obtain ⟨normal,choices⟩ := normalized_branch_models H h W positive gate models
  let value (j : h.J) := (trace (W j))⁻¹ • W j
  have existsModel (j : h.J) (nonzero : value j ≠ 0) :
      ∃ B : Channel.Blocks X Y,value j = B.rho := (choices j).resolve_left nonzero
  let model (j : h.J) : Option (Channel.Blocks X Y) :=
    if zero : value j = 0 then none else some (Classical.choose (existsModel j zero))
  have eq (j : h.J) : value j = branchRho (model j) := by
    by_cases zero : value j = 0
    · simp [model,zero,branchRho]
    · simpa [model,zero,branchRho] using Classical.choose_spec (existsModel j zero)
  have rhoGate : h.Controls (P.pair Q) (fun j => branchRho (model j)) := by
    have same : (fun j => (trace (W j))⁻¹ • W j) = (fun j => branchRho (model j)) := funext eq
    exact same ▸ normal
  exact ⟨model,branch_copy_from_normalized H h model (branch_normalize_left H h model rhoGate),
    fun j => branchLine_sectors (model j),fun j => (eq j).symm⟩

include H in
theorem copy_of_guarded_matched_branches {R : Placement C D X}
    (W : h.J → Op (X × X)) (guard : h.J → Op X)
    (hermitian : ∀ j,(guard j)ᴴ = guard j) (idem : ∀ j,guard j * guard j = guard j)
    (positive : ∀ j,(W j).PosSemidef)
    (gate : h.Controls (P.pair R) W)
    (guarded : ∀ j,(guard j ⊗ₖ guard j) * W j = W j)
    (models : ∀ j,W j = 0 ∨ ∃ (c : ℂ) (B : Channel.Blocks X X),c ≠ 0 ∧ B.rho = c • W j) :
    ∃ model : h.J → Option (Channel.Blocks X X),
      h.Controls (P.pair P)
        (fun j => Register.control (branchLine (model j)) (branchLine (model j))) ∧
      (∀ j,Sectors (branchLine (model j))) ∧
      (∀ j,branchRho (model j) = (trace (W j))⁻¹ • W j) ∧
      ∀ j i,guard j * branchLine (model j) i = branchLine (model j) i := by
  obtain ⟨model,copy,sectors,normal⟩ := copy_of_matched_branches H h W positive gate models
  refine ⟨model,copy,sectors,normal,?_⟩
  intro j
  have normalized := normal j
  generalize model j = entry at normalized ⊢
  cases entry with
  | none => exact fun i => Fin.elim0 i
  | some B =>
    have rho : B.rho = (trace (W j))⁻¹ • W j := normalized
    have guardRho : (guard j ⊗ₖ guard j) * B.rho = B.rho := by
      rw [rho,Matrix.mul_smul,guarded]
    exact MatchedSpace.block_supported_of_guard B (guard j) (hermitian j) (idem j) guardRho

end Holant.Pauli.History

namespace Holant.Pauli.Conditional
open Matrix Channel Channel.Filtration.ReplayOp
open scoped Classical Kronecker

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] {E : I → Op X}

omit [DecidableEq X] in
theorem Sectors.clasp_copy (h : Sectors E) (traceOne : ∀ i,trace (E i) = 1) :
    clasp (Register.control E E) (Register.control E E) = Register.control E E := by
  rw [Register.control,clasp_sum]
  simp only [clasp_sum',clasp_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [h.idem,traceOne,one_smul]
  · intro j _ ne
    rw [h.orth _ _ ne.symm,Matrix.trace_zero,zero_smul]

end Holant.Pauli.Conditional
