import Holant.MachineFibreGaugePort

/-! Read both matrices in one local coordinate system, independently of how the wire and its sector were named. -/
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


omit [∀ x,Fintype (J x)] in
theorem selectedFrameUV_from_local (a : (W).LabelsAt v) (i : Holant.Oracle.Modular.ports (G x) v)
    (large : d ^ 2 < p x) (s : Shape (Fin d) d) (sh : selected₀ a i = s)
    (wire : (S x).C) (sector : Fin d)
    (ew : wire = (Many.ends (G x) ⟨v,i⟩).1) (ej : sector = (blk a i).val)
    (live : heads.P ⟨x,wire⟩ sector ≠ 0)
    (shape : (joint.books sector).shape ⟨⟨x,wire⟩,live⟩ = s) :
    let word := heads.gaugePortWord joint x v a i large s sh
    let h := fun _ : Unit => (⟨x,wire⟩ : Data.HeadRequest S)
    (∀ u,(joint.selectedFrameU h (fun _ => sector) (fun _ => live) s (fun _ => shape) u).map
      (θ x).toRingHom = (heads.physicalPortSearchedU joint x v a i large).submatrix id word.symm) ∧
    (∀ u,(joint.selectedFrameV h (fun _ => sector) (fun _ => live) s (fun _ => shape) u).map
      (θ x).toRingHom = (heads.physicalPortSearchedV joint x v a i large).submatrix word.symm id) := by
  subst wire
  subst sector
  subst s
  let digits := heads.physicalPortDigits joint x v a i large
  let state : JointFrame.Book.Active (fun w => heads.P w (blk a i).val) := ⟨wh i,(blk a i).property⟩
  let U := ((joint.books (blk a i).val).U state).map (θ x).toRingHom
  let V := ((joint.books (blk a i).val).V state).map (θ x).toRingHom
  constructor
  · intro u
    ext r z₀
    change U r z₀ = U r (digits (digits.symm z₀))
    rw [Equiv.apply_symm_apply]
  · intro u
    ext z₀ r
    change V z₀ r = V (digits (digits.symm z₀)) r
    rw [Equiv.apply_symm_apply]

end Holant.Oracle.Modular.TerminalProjectors
