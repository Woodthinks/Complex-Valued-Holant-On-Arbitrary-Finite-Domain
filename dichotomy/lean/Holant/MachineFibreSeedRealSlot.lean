import Holant.MachineFibreSeedAxisLetter

/-! Application of the padded word equivalence at an occupied letter. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Channel.Filtration.Physical
  Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Tour Oracle.Book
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
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

namespace SeedBranch
open VisitBranch (Axis Letter Config slotShape ports portCollect portCollect_read flattenDigits)
variable (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (q : Input heads joint t)
local notation "request" => q.val.val.val
local notation "root" => (request).origin
local notation "v" => (((S root).formalIncidence (request).start).1)
local notation "W" => (model root).model.scan.Selection
local notation "B" => (model root).model.placement.viewed

variable (a : ((model ((q.val.val.val).origin)).model.scan.Selection).LabelsAt ((((terminalData T G ρ e i₀ z) ((q.val.val.val).origin)).formalIncidence (q.val.val.val).start).1)) (labels : (heads.visitPhysicalRows (q.val.val.val) a).val = (q.val.val.val).labels)
  (large : (Fintype.card D) ^ 2 < p ((q.val.val.val).origin))

private theorem digit_compose {U A B₀ : Type} {c : ℕ} {s s' r : Shape U c}
    (a₀ : r = s) (a₁ : r = s') (u : U) (z₀ : ShapeWord s')
    (L : A ≃ B₀) (K : B₀ ≃ ShapeLetter s u) (x : A)
    (eq : Equiv.cast (congrArg ShapeWord a₀) ((Equiv.cast (congrArg ShapeWord a₁)).symm z₀) u = K (L x)) :
    z₀ u = (L.trans (K.trans
      (Equiv.cast (congrArg (fun a => ShapeLetter a u) (a₀.symm.trans a₁))))) x := by
  cases a₀
  cases a₁
  exact eq

set_option maxHeartbeats 895000 in
omit [(x : X) → Fintype (J x)] in
theorem physicalRowEquiv_axis (word : Pauli.Change.Config ((W).Row v a)) (r : (W).Positions v) :
    physicalRowEquiv heads joint t q a labels large word (physicalAxis heads joint t q r.1 r.2) =
      physicalAxisLetter heads joint t q a labels large r (word r) := by
  let i := r.1
  let slot := r.2
  let w := localHead (T := T) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) (G := G) root v i
  let j := heads.localBlockEquiv root v i (a i)
  let k := ((B).rename ⟨v,i⟩).axis slot
  let u := slotNumber (model := model) w k
  let back := heads.selectedShape_eq_geometric joint w j large
  let shape := physical_shape_at_port heads joint t q a labels large i
  let L₀ := heads.portCell root v i (a i) slot
  let K₀ := paddedLetter (heads.numberedSlots w) (heads.geometricSlot_le w j) k
  let digits : ShapeWord (slotShape (D := D) t (portIndex heads joint t q i)) :=
    fun z₁ => physicalRowEquiv heads joint t q a labels large word (portIndex heads joint t q i,z₁)
  have follows := physicalRowEquiv_at heads joint t q a labels large word i slot
  have computed := digit_compose back shape u digits L₀ K₀ (word r) follows
  change digits u = _
  change _ = (L₀.trans (K₀.trans
    (Equiv.cast (congrArg (fun a => ShapeLetter a u) (back.symm.trans shape))))) (word r)
  exact computed

end SeedBranch
end Holant.Oracle.Modular.TerminalProjectors
