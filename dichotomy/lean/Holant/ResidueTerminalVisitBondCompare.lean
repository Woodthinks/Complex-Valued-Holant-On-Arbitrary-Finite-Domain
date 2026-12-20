import Holant.MachineRegisteredTrialShapeAxes
import Holant.ResidueTerminalVisitPhysicalTarget

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Channel.Filtration.Physical
  Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Chart.Weyl Oracle.Tour Oracle.Book
  Descent Many.Restart Pauli Pauli.Sites.Selection Change
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := UniformNormalMenus.bookPalette D b M N)
    (E := UniformNormalMenus.bookExclusions D b M N (UniformNormalMenus.coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

namespace VisitBranch
open Oracle.Transfer UniformNormalMenus Pauli.Sites.Selection.Plan.Viewed

private theorem compareIndex {A B U V : Type} [Fintype U] [Fintype V]
    (first : U ≃ A) (second : V ≃ B) (test : (A ≃ B) → Prop)
    {positive : Prop} (yes : ∀ c,test c ↔ positive)
    (size : positive → Fintype.card U = Fintype.card V) :
    (if h : Nonempty (A ≃ B) then test (Classical.choice h) else False) ↔ positive := by
  split
  · exact yes _
  · rename_i absent
    exact iff_of_false id fun h => absent ⟨first.symm.trans ((Fintype.equivOfCardEq (size h)).trans second)⟩

variable (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (q : Input heads joint t)
local notation "request" => q.val.val.val
local notation "root" => (request).origin
local notation "v" => (((S root).formalIncidence (request).start).1)
local notation "W" => (model root).model.scan.Selection

omit [(x : X) → Fintype (J x)] in
theorem numericalBond_at : heads.visitNumericalBond joint request ↔ canonicalBond heads joint t q := by
  rcases q with ⟨q,rfl⟩
  constructor
  · rintro ⟨_,_,h⟩
    exact h
  · exact fun h => ⟨q.val.property,q.property,h⟩

set_option maxHeartbeats 590000 in
omit [(x : X) → Fintype (J x)] in
/-- Every active occupied request is classified by its actual physical
row and the two formal ends of that request. -/
theorem numericalBond_iff_physical_actual
    (book : ∀ x,NormalBook (model x).model)
    (a : (W).LabelsAt v) (labels : (heads.visitPhysicalRows request a).val = (request).labels)
    (large : d ^ 2 < p root) (live : heads.visitCompressedLive joint request)
    (i j : (W).Positions v) (different : i ≠ j)
    (start : (request).start = routeFormalEnd (model := model) root ⟨⟨v,i.1⟩,i.2⟩)
    (finish : Data.formalFlip (request).finish = routeFormalEnd (model := model) root ⟨⟨v,j.1⟩,j.2⟩) :
    ∀ R₀ : Pauli.Sites.Selection.Plan.Viewed.Block (A := (model root).model.scan.diagonal) (F := (model root).model.placement.slots)
      (f := ((model root).model.scan.r.updated (model root).model.scan.adjusted (book root).original)) v a,
      heads.visitNumericalBond joint request ↔ R₀.ready.Bond i j := by
  intro R₀
  have source := physicalAxis_eq_source heads joint t q i.1 i.2 start
  have target := physicalAxis_eq_target heads joint t q j.1 j.2 finish
  let first : (W).Row v a i ≃ Letter (D := D) t (sourceAxis heads joint t q) :=
    (physicalAxisLetter heads joint t q a labels large i).trans (Equiv.cast (congrArg (Letter (D := D) t) source))
  let second : (W).Row v a j ≃ Letter (D := D) t (targetAxis heads joint t q) :=
    (physicalAxisLetter heads joint t q a labels large j).trans (Equiv.cast (congrArg (Letter (D := D) t) target))
  have yes := fun align => shapeBond_iff_physical_actual heads joint t q book a labels large live
    i j different source target align R₀
  have compare := compareIndex first second
    (fun c => shapeBond heads joint t (sourceAxis heads joint t q) (targetAxis heads joint t q)
      (axes_ne heads joint t q) c q) (positive := R₀.ready.Bond i j) yes (fun bond => bond.same.symm)
  have canon := canonicalBond_at heads joint t q (sourceAxis heads joint t q) (targetAxis heads joint t q)
    rfl rfl (axes_ne heads joint t q)
  exact (numericalBond_at heads joint t q).trans (canon.symm.trans compare)
end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
