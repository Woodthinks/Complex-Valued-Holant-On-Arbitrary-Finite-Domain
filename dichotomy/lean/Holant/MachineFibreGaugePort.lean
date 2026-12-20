import Holant.ResidueTerminalPortJointGauge
import Holant.ResidueTerminalSelectedEndMap

/-! The ordered slot names and their words in an arbitrary equal shape. Proofs of the shape equality do not affect the lifts. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Channel.Filtration.Physical
  Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Chart.Weyl Oracle.Tour Oracle.Book
  Oracle.Transfer Descent Many.Restart Pauli Pauli.Sites.Selection Change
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
local notation "idx" => Pauli.Sites.Selection.matrixAlphabet D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)


variable (x : X) (v : Fin (G x).vertices)
local notation "W" => (model x).model.scan.Selection
local notation "B" => (model x).model.placement.viewed
local notation "wh" => (localHead (T := T) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) (G := G) x v)
local notation "item₀" => (fun i : Holant.Oracle.Modular.ports (G x) v => (W).item ⟨v,i⟩)
local notation "blk" => (fun (a : (W).LabelsAt v) (i : Holant.Oracle.Modular.ports (G x) v) =>
  heads.localBlockEquiv x v i (a i))
local notation "selected₀" => (fun (a : (W).LabelsAt v) (i : Holant.Oracle.Modular.ports (G x) v) =>
  joint.selectedShape (wh i) (blk a i).val (blk a i).property)
local notation "serial" => (fun i : Holant.Oracle.Modular.ports (G x) v =>
  ((B).rename ⟨v,i⟩).axis.toEmbedding.trans (heads.numberedSlots (wh i)))


def gaugePortLetter (a : (W).LabelsAt v) (i : Holant.Oracle.Modular.ports (G x) v)
    (large : d ^ 2 < p x) (s : Shape (Fin d) d) (sh : selected₀ a i = s)
    (slot : (item₀ i).L.I) : (item₀ i).L.T (a i) slot ≃ ShapeLetter s (serial i slot) := by
  let w := wh i
  let j := blk a i
  let k := ((B).rename ⟨v,i⟩).axis slot
  let h : heads.geometricShape w j = s := (heads.selectedShape_eq_geometric joint w j large).symm.trans sh
  exact (heads.portCell x v i (a i) slot).trans
    ((paddedLetter (heads.numberedSlots w) (heads.geometricSlot_le w j) k).trans
      (Equiv.cast (congrArg (fun z₀ => ShapeLetter z₀ (slotNumber (model := model) w k)) h)))

def gaugePortWord (a : (W).LabelsAt v) (i : Holant.Oracle.Modular.ports (G x) v)
    (large : d ^ 2 < p x) (s : Shape (Fin d) d) (sh : selected₀ a i = s) :
    Config ((item₀ i).L.T (a i)) ≃ ShapeWord s :=
  (heads.physicalPortDigits joint x v a i large).trans (Equiv.cast (congrArg ShapeWord sh))

private theorem cast_port_digit {I C E : Type} {n : ℕ} {r s s' : Shape I n}
    (h : r = s) (k : r = s') (i : I) (z₀ : ShapeWord r)
    (L₀ : C ≃ E) (K₀ : E ≃ ShapeLetter s i) (a : C)
    (u : Equiv.cast (congrArg ShapeWord h) z₀ i = K₀ (L₀ a)) :
    Equiv.cast (congrArg ShapeWord k) z₀ i =
      (L₀.trans (K₀.trans (Equiv.cast (congrArg (fun t => ShapeLetter t i) (h.symm.trans k))))) a := by
  cases h
  cases k
  exact u

omit [∀ x,Fintype (J x)] in
theorem gaugePortWord_at (a : (W).LabelsAt v) (i : Holant.Oracle.Modular.ports (G x) v)
    (large : d ^ 2 < p x) (s : Shape (Fin d) d) (sh : selected₀ a i = s)
    (word : Config ((item₀ i).L.T (a i))) (slot : (item₀ i).L.I) :
    heads.gaugePortWord joint x v a i large s sh word (serial i slot) =
      heads.gaugePortLetter joint x v a i large s sh slot (word slot) := by
  let w := wh i
  let j := blk a i
  let k := ((B).rename ⟨v,i⟩).axis slot
  exact cast_port_digit (heads.selectedShape_eq_geometric joint w j large) sh
    (slotNumber (model := model) w k) (heads.physicalPortDigits joint x v a i large word)
    (heads.portCell x v i (a i) slot)
    (paddedLetter (heads.numberedSlots w) (heads.geometricSlot_le w j) k) (word slot)
    (heads.physicalPortDigits_at joint x v a i large word slot)

omit [∀ x,Fintype (J x)] in
theorem gaugePortWord_padding (a : (W).LabelsAt v) (i : Holant.Oracle.Modular.ports (G x) v)
    (large : d ^ 2 < p x) (s : Shape (Fin d) d) (sh : selected₀ a i = s)
    (k : Fin d) (absent : ∀ slot,serial i slot ≠ k) :
    Subsingleton (ShapeLetter s k) := by
  let w := wh i
  let j := blk a i
  let name := ((B).rename ⟨v,i⟩).axis
  have missing : ∀ slot,heads.numberedSlots w slot ≠ k := by
    intro slot hit
    apply absent (name.symm slot)
    exact (congrArg (heads.numberedSlots w) (name.apply_symm_apply slot)).trans hit
  have geom : heads.geometricShape w j = s :=
    (heads.selectedShape_eq_geometric joint w j large).symm.trans sh
  have zero : (s k).val = 0 := by
    rw [← geom]
    exact heads.geometricShape_absent w j k missing
  unfold ShapeLetter
  rw [zero]
  change Subsingleton (Fin 1)
  infer_instance

end Holant.Oracle.Modular.TerminalProjectors
