import Holant.MachineFibreSeedRealSlot

/-! Every absent letter has a singleton alphabet. The word restriction keeps the other letters fixed. -/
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

include a labels large in
omit [(x : X) → Fintype (J x)] in
/-- An axis with no physical slot is a padded one-point alphabet. -/
theorem physicalAxis_absent_subsingleton (k : Axis (D := D) t)
    (missing : ∀ r : (W).Positions v,physicalAxis heads joint t q r.1 r.2 ≠ k) :
    Subsingleton (Letter (D := D) t k) := by
  let i := (portEquiv heads joint t q).symm k.1
  let w := localHead (T := T) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) (G := G) root v i
  let j := heads.localBlockEquiv root v i (a i)
  have absent (slot : (terminalHead model w).U.L.I) : slotNumber (model := model) w slot ≠ k.2 := by
    intro h
    let localSlot := ((B).rename ⟨v,i⟩).axis.symm slot
    have hit : physicalAxis heads joint t q i localSlot = k := by
      apply Prod.ext
      · exact (portEquiv heads joint t q).apply_symm_apply k.1
      · exact (congrArg (slotNumber (model := model) w) (((B).rename ⟨v,i⟩).axis.apply_symm_apply slot)).trans h
    exact missing ⟨i,localSlot⟩ hit
  have shape : (slotShape (D := D) t k.1 k.2).val = 0 := by
    have branch := physical_shape_at_port heads joint t q a labels large i
    have geom := heads.selectedShape_eq_geometric joint w j large
    have eq : slotShape (D := D) t k.1 = heads.geometricShape w j := by
      let U := portEquiv heads joint t q
      have same : portIndex heads joint t q i = k.1 := U.apply_symm_apply k.1
      exact (congrArg (slotShape (D := D) t) same).symm.trans (branch.symm.trans geom)
    rw [eq]
    exact heads.geometricShape_absent w j k.2 absent
  change Subsingleton (Fin (max 1 ((slotShape (D := D) t k.1 k.2).val)))
  rw [shape]
  change Subsingleton (Fin 1)
  infer_instance

omit [(x : X) → Fintype (J x)] in
/-- Every branch spectator either reads an unchanged physical slot or
is the unique value of a padded axis. -/
theorem physicalRowEquiv_restRead (i j : (W).Positions v) (x y : Pauli.Change.Config ((W).Row v a))
    (same : ∀ r,r ≠ i → r ≠ j → x r = y r) :
    ∀ k : Axis (D := D) t,k ≠ physicalAxis heads joint t q i.1 i.2 →
      k ≠ physicalAxis heads joint t q j.1 j.2 →
      physicalRowEquiv heads joint t q a labels large x k =
        physicalRowEquiv heads joint t q a labels large y k := by
  intro k ki kj
  by_cases hit : ∃ r : (W).Positions v,physicalAxis heads joint t q r.1 r.2 = k
  · obtain ⟨r,rfl⟩ := hit
    have ri : r ≠ i := fun eq => ki (by subst r; rfl)
    have rj : r ≠ j := fun eq => kj (by subst r; rfl)
    exact (physicalRowEquiv_axis heads joint t q a labels large x r).trans
      ((congrArg (physicalAxisLetter heads joint t q a labels large r) (same r ri rj)).trans
        (physicalRowEquiv_axis heads joint t q a labels large y r).symm)
  · have missing : ∀ r : (W).Positions v,physicalAxis heads joint t q r.1 r.2 ≠ k := fun r e => hit ⟨r,e⟩
    let _ := physicalAxis_absent_subsingleton heads joint t q a labels large k missing
    exact Subsingleton.elim _ _
end SeedBranch
end Holant.Oracle.Modular.TerminalProjectors
