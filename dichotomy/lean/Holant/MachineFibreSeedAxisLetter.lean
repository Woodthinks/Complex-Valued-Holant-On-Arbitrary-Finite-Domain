import Holant.MachineFibreSeedPhysicalAxes

/-! A physical letter is represented in the source alphabet by its ordered slot label. -/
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

section Cell
variable (x : X) (v : Fin (G x).vertices)
local notation "W" => (model x).model.scan.Selection
local notation "B" => (model x).model.placement.viewed
local notation "wh" => (localHead (T := T) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) (G := G) x v)

def seedPortLetter (a : (W).LabelsAt v) (i : Holant.Oracle.Modular.ports (G x) v)
    (slot : ((W).item ⟨v,i⟩).L.I) (large : d ^ 2 < p x) (s : Shape (Fin d) d)
    (shape : (joint.books (heads.localBlockEquiv x v i (a i)).val).shape
      ⟨wh i,(heads.localBlockEquiv x v i (a i)).property⟩ = s) :
    ((W).item ⟨v,i⟩).L.T (a i) slot ≃ ShapeLetter s
      (slotNumber (model := model) (wh i) (((B).rename ⟨v,i⟩).axis slot)) := by
  let w := wh i
  let j := heads.localBlockEquiv x v i (a i)
  let k := ((B).rename ⟨v,i⟩).axis slot
  let h : heads.geometricShape w j = s :=
    (heads.selectedShape_eq_geometric joint w j large).symm.trans shape
  exact (heads.portCell x v i (a i) slot).trans
    ((paddedLetter (heads.numberedSlots w) (heads.geometricSlot_le w j) k).trans
      (Equiv.cast (congrArg (fun z₀ => ShapeLetter z₀ (slotNumber (model := model) w k)) h)))

end Cell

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

/-- The branch letter at a real slot is precisely the physical letter,
after the terminal port renaming and finite ordinal choice. -/
def physicalAxisLetter (r : (W).Positions v) : (W).Row v a r ≃ Letter (D := D) t
    (physicalAxis heads joint t q r.1 r.2) :=
  heads.seedPortLetter joint root v a r.1 r.2 large
    (slotShape (D := D) t (portIndex heads joint t q r.1))
    (physical_shape_at_port heads joint t q a labels large r.1)

end SeedBranch
end Holant.Oracle.Modular.TerminalProjectors
