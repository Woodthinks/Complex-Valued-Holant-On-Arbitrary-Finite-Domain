import Holant.ResiduePhaseConnector
import Holant.ResiduePhaseColumnRead
import Holant.ResiduePhaseBridge
import Holant.ResiduePhaseMaskRead
import Holant.ClassicalRoutePhysicalMenu

/-! An observed pair contributes the same matrix in the physical
coordinates and in the paired-column comparison. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Oracle.Transfer Oracle.Chart.Transfer Slot.Toral Slot.Hilbert
open ClassicalSum.Cycle.Transition
open scoped Classical MatrixOrder ComplexOrder

variable {α D V : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle α} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}

open Oracle.Chart.Weyl Pauli.Route

local notation "box" => Fintype.card (D × D)
local notation "idx" => matrixAlphabet D

private theorem one_in_coordinates {A : Type} [d : DecidableEq A] {M : Matrix A A ℂ}
    (hM : M = 1) (e : DecidableEq A) : letI := e; M = 1 := by
  have eq : e = d := Subsingleton.elim _ _
  subst e
  exact hM

private theorem frame_sides {A : Type} [Fintype A] [d : DecidableEq A]
    (U : Matrix.unitaryGroup A ℂ) (d' : DecidableEq A) :
    letI := d'
    U.valᴴ * U.val = 1 ∧ U.val * U.valᴴ = 1 ∧
      U.valᵀ * (U.valᴴ)ᵀ = 1 ∧ (U.valᴴ)ᵀ * U.valᵀ = 1 := by
  have e : d' = d := Subsingleton.elim _ _
  subst d'
  have l : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have r : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  exact ⟨l,r,by rw [← Matrix.transpose_mul,l,Matrix.transpose_one],
    by rw [← Matrix.transpose_mul,r,Matrix.transpose_one]⟩

set_option maxHeartbeats 1400000 in
theorem read_paired {A J Ω : Type} [Fintype A] [DecidableEq A] [Field J] [Field Ω]
    (ν : Descent.Place Ω) (φ : J →+* Ω)
    {v : V} {l : W.LabelsAt v} {i j : W.Positions v}
    (a : A ≃ W.Row v l i) (b : A ≃ W.Row v l j)
    (U : Matrix.unitaryGroup (W.Row v l i) ℂ) (V₀ : Matrix.unitaryGroup (W.Row v l j) ℂ)
    {r : ℕ} (key : Key r box J)
    {B B' : Matrix A A Ω} (bi : B * B' = 1 ∧ B' * B = 1)
    {P₀ Q₀ : Matrix (Fin box) (Fin box) Ω}
    (source : SlotLift P₀ A) (target : SlotLift Q₀ A)
    (g h : Pauli.Route.SpinFrame D Ω)
    (leftFrame : ∃ x : ℂ,∃ hx : x ≠ 0, SlotLift.ReadsNumbered idx a
      g.2.matrixLift ((W.rawPointSlot (W.point v l i)).rescale x hx)
      g.1.matrixLift source U.val U.valᴴ ν)
    (rightFrame : ∃ y : ℂ,∃ hy : y ≠ 0, SlotLift.ReadsNumbered idx b
      h.2.matrixLift ((W.rawPointSlot (W.point v l j)).rescale y hy).transpose
      h.1.matrixLift target (V₀.valᴴ)ᵀ V₀.valᵀ ν)
    (compare : ∀
    (C : Matrix A A ℂ)
    (_along : Along ν C B)
    (a b : Pauli.Route.SpinFrame D Ω)
    {P Q : Matrix (Fin box) (Fin box) ℂ}
    (s : SlotLift P A) (u : SlotLift Q A)
    (_sourceU : Along ν s.U
      (Along.SlotCoordinates.reframe source (Pauli.Route.numberedGauge idx a.2)).U)
    (_sourceV : Along ν s.V
      (Along.SlotCoordinates.reframe source (Pauli.Route.numberedGauge idx a.2)).V)
    (_targetU : Along ν u.U
      (Along.SlotCoordinates.reframe target (Pauli.Route.numberedGauge idx b.2)).U)
    (_targetV : Along ν u.V
      (Along.SlotCoordinates.reframe target (Pauli.Route.numberedGauge idx b.2)).V)
    (physicalForward physicalBackward : Matrix (Fin box) (Fin box) ℂ)
    (_pf : (Pauli.Route.numberedGauge idx a.1).U * physicalForward *
      (Pauli.Route.numberedGauge idx b.1).V = s.bridge u C C⁻¹)
    (_pb : (Pauli.Route.numberedGauge idx b.1).U * physicalBackward *
      (Pauli.Route.numberedGauge idx a.1).V = u.bridge s C⁻¹ C),
      (Pauli.Route.Comparison.ofSpinFrames idx ν.A.subtype ν.reduce φ Subtype.val_injective).reads
        a b (ClassicalSum.Cycle.Transition.C physicalForward physicalBackward) key.2.2)
    {f : ∀ w,Change.Config (Local I (fun _ => D) w) → ℂ}
    (flat : W.Flat f) {scale : ℂ}
    (ready : Change.Ready (scale • W.ketAt f v l)) (bond : ready.Bond i j)
    (paired : Change.Paired (scale • W.ketAt f v l) i j)
    (c : ℂ) (hc : c ≠ 0)
    (along : Along ν (c • (U.val.submatrix a a * paired.W.submatrix a b * V₀.valᵀ.submatrix b b)) B) :
    (Pauli.Route.Comparison.ofSpinFrames idx ν.A.subtype ν.reduce φ Subtype.val_injective).reads g h
      ((W.transition f v i j l).submatrix ((idx).prodCongr idx) ((idx).prodCongr idx)) key.2.2 := by
  let C := c • (U.val.submatrix a a * paired.W.submatrix a b * V₀.valᵀ.submatrix b b)
  have inv : C * C⁻¹ = 1 :=
    (Along.integral_slice_inverse ν along
      bi.1 bi.2).1
  have unitU := frame_sides U (fun x y => Classical.propDecidable (x = y))
  have unitV := frame_sides V₀ (fun x y => Classical.propDecidable (x = y))
  obtain ⟨ul,ur,_,_⟩ := unitU
  obtain ⟨_,_,vl,vr⟩ := unitV
  refine leftFrame.elim ?_
  intro r hr
  refine hr.elim ?_
  intro lr left
  refine rightFrame.elim ?_
  intro t' ht
  refine ht.elim ?_
  intro lt right
  let S₀ := (W.rawPointSlot (W.point v l i)).rescale r lr
  let T₀ := ((W.rawPointSlot (W.point v l j)).rescale t' lt).transpose
  let s := S₀.placedSlot idx a g.1.matrixLift U.val U.valᴴ ul ur
  let u := T₀.placedSlot idx b h.1.matrixLift (V₀.valᴴ)ᵀ V₀.valᵀ vl vr
  let M₀ := paired.W
  let N₀ := bondBack M₀
  have base := one_in_coordinates (bondBack_inverse M₀ (flat.proportional l ready bond paired))
    (fun x y => Classical.propDecidable (x = y))
  have placement := S₀.bridge_pair_coordinates T₀ idx a b g.1.matrixLift h.1.matrixLift
    U.val U.valᴴ (V₀.valᴴ)ᵀ V₀.valᵀ ul ur vl vr M₀ N₀ base C C⁻¹ c hc rfl
    (one_in_coordinates inv (fun x y => Classical.propDecidable (x = y)))
  have connector := physical_connector_pair flat ready bond paired r t' lr lt
  dsimp only at connector
  rw [connector]
  exact compare C along g h s u
    (left ul ur).1 (left ul ur).2 (right vl vr).1 (right vl vr).2
    ((S₀.bridge T₀ M₀ N₀).submatrix idx idx)
    ((T₀.bridge S₀ N₀ M₀).submatrix idx idx) placement.1 placement.2

end Holant.Pauli.Sites.Selection
