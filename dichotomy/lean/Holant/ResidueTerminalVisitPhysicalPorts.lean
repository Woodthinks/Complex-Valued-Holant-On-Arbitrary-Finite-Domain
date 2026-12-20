import Holant.ResidueTerminalPortCoordinates
import Holant.ResidueTerminalVisitBranchAxes

/-! Reindex every physical local row into the fixed finite-control
visit branch, retaining the physical incidence and slot names. -/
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

namespace VisitBranch
variable (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (q : Input heads joint t)
local notation "request" => q.val.val.val
local notation "root" => (request).origin
local notation "v" => (((S root).formalIncidence (request).start).1)
local notation "W" => (model root).model.scan.Selection
local notation "B" => (model root).model.placement.viewed

variable (a : ((model ((q.val.val.val).origin)).model.scan.Selection).LabelsAt ((((terminalData T G ρ e i₀ z) ((q.val.val.val).origin)).formalIncidence (q.val.val.val).start).1)) (labels : (heads.visitPhysicalRows (q.val.val.val) a).val = (q.val.val.val).labels)
  (large : (Fintype.card D) ^ 2 < p ((q.val.val.val).origin))

include labels in
omit [(x : X) → Fintype (J x)] [∀ (x : X), CharP (Ω x) (p x)] [∀ (x : X), CharP (J x) (p x)] in
theorem physical_shape_at_port (_large : (Fintype.card D) ^ 2 < p root) (i : Holant.Oracle.Modular.ports (G root) v) :
    joint.selectedShape (localHead (T := T) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) (G := G) root v i)
        (heads.localBlockEquiv root v i (a i)).val
        (heads.localBlockEquiv root v i (a i)).property =
      slotShape (D := D) t (portIndex heads joint t q i) := by
  have eq := shape_at_port heads joint t q i
  have label := congrFun labels i
  have transport {c b : Fin d} (e : c = b) (w : Data.HeadRequest S)
      (u : heads.P w c ≠ 0) (v' : heads.P w b ≠ 0) :
      (joint.books c).shape ⟨w,u⟩ = (joint.books b).shape ⟨w,v'⟩ := by
    subst b
    rfl
  exact (transport label _ (heads.localBlockEquiv root v i (a i)).property
    (q.val.val.property i)).trans eq

def portCollect {A V₁ : Type} (C : V₁ → Type) (e : A ≃ V₁) :
    (∀ i,C (e i)) ≃ (∀ j,C j) :=
  Equiv.piCongrLeft C e

theorem portCollect_read {A V₁ : Type} (C : V₁ → Type) (e : A ≃ V₁)
    (f : ∀ i,C (e i)) (i : A) : portCollect C e f (e i) = f i := by
  simp [portCollect]

def flattenDigits :
    (∀ i, ShapeWord (slotShape (D := D) t i)) ≃ VisitBranch.Config (D := D) t where
  toFun z p := z p.1 p.2
  invFun z i s := z (i,s)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Physical port digits in the fixed branch alphabet. -/
def physicalRowEquiv : Pauli.Change.Config ((W).Row v a) ≃ VisitBranch.Config (D := D) t :=
  (heads.physicalRowDigits joint root v a large).trans
    ((Equiv.piCongrRight (fun i => Equiv.cast
       (congrArg ShapeWord (physical_shape_at_port heads joint t q a labels large i)))).trans
       ((portCollect (fun i => ShapeWord (slotShape (D := D) t i))
         (portEquiv heads joint t q)).trans (flattenDigits (D := D) t)))

/-- The branch axis associated with an actual incidence/slot uses the
same slot number and port index as the runtime request. -/
def physicalAxis (i : Holant.Oracle.Modular.ports (G root) v) (slot : ((W).item ⟨v,i⟩).L.I) : Axis (D := D) t :=
  (portIndex heads joint t q i,
    slotNumber (model := model) (localHead (T := T) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) (G := G) root v i)
      (((B).rename ⟨v,i⟩).axis slot))

set_option maxHeartbeats 645000 in
omit [(x : X) → Fintype (J x)] in
theorem physicalRowEquiv_at (word : Pauli.Change.Config ((W).Row v a))
    (i : Holant.Oracle.Modular.ports (G root) v) (slot : ((W).item ⟨v,i⟩).L.I) :
    let w := localHead (T := T) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) (G := G) root v i
    let j := heads.localBlockEquiv root v i (a i)
    let shape := physical_shape_at_port heads joint t q a labels large i
    let back := heads.selectedShape_eq_geometric joint w j large
    let digit := (Equiv.cast (congrArg ShapeWord back))
      ((Equiv.cast (congrArg ShapeWord shape)).symm
        (fun k => physicalRowEquiv heads joint t q a labels large word
          (portIndex heads joint t q i,k)))
    digit (physicalAxis heads joint t q i slot).2 =
      paddedLetter (heads.numberedSlots w) (heads.geometricSlot_le w j)
        (((B).rename ⟨v,i⟩).axis slot)
        (heads.portCell root v i (a i) slot ((Slot.Array.group ((W).grids v) a word i) slot)) := by
  have read : (fun k => physicalRowEquiv heads joint t q a labels large word
        (portIndex heads joint t q i,k)) =
      Equiv.cast (congrArg ShapeWord (physical_shape_at_port heads joint t q a labels large i))
        (heads.physicalRowDigits joint root v a large word i) := by
    exact portCollect_read (fun u => ShapeWord (slotShape (D := D) t u)) (portEquiv heads joint t q)
      (fun j => Equiv.cast (congrArg ShapeWord (physical_shape_at_port heads joint t q a labels large j))
        (heads.physicalRowDigits joint root v a large word j)) i
  let w := localHead (T := T) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) (G := G) root v i
  let j := heads.localBlockEquiv root v i (a i)
  let e₁ := Equiv.cast (congrArg ShapeWord (physical_shape_at_port heads joint t q a labels large i))
  let e₂ := Equiv.cast (congrArg ShapeWord (heads.selectedShape_eq_geometric joint w j large))
  exact (congrArg (fun u => e₂ u (physicalAxis heads joint t q i slot).2)
      (e₁.symm_apply_eq.mpr read)).trans
    (heads.physicalPortDigits_at joint root v a i large ((Slot.Array.group ((W).grids v) a word) i) slot)

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
