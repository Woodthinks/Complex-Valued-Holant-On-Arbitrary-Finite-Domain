import Holant.MachineFibreGaugeFrame

/-! The selected directed slot is the physical slot in the local frame. Both directions use the inverse of the same product of letter equivalences. -/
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
theorem selectedEnd_as_port (a : (W).LabelsAt v) (i : Holant.Oracle.Modular.ports (G x) v)
    (slot : (item₀ i).L.I) (large : d ^ 2 < p x)
    (s : Shape (Fin d) d) (sh : selected₀ a i = s)
    (finish : End ((S x).formalSize d)) (sector : Fin d)
    (ew : (S x).formalWire finish = (Many.ends (G x) ⟨v,i⟩).1)
    (ej : sector = (blk a i).val)
    (live : heads.P ⟨x,(S x).formalWire finish⟩ sector ≠ 0)
    (shape : (joint.books sector).shape ⟨⟨x,(S x).formalWire finish⟩,live⟩ = s)
    (k : Fin d) (same : (S x).formalSlot finish = k)
    (positive : 0 < (s k).val) (unit : (Fintype.card (Rest (ShapeLetter s) k) : J x) ≠ 0)
    (order : serial i slot = k)
    (u : (item₀ i).L.T (a i) slot ≃ ShapeLetter s k)
    (uEq : u = (heads.gaugePortLetter joint x v a i large s sh slot).trans
      (Equiv.cast (congrArg (ShapeLetter s) order))) :
    let f := u.prodCongr u
    let A₀ := stack (heads.physicalPortSearchedU joint x v a i large)
      (heads.physicalPortSearchedV joint x v a i large) * slotEmbedding (K := Ω x) (A := (item₀ i).L.T (a i)) slot
    let B₀ := slotReadback (K := Ω x) (A := (item₀ i).L.T (a i)) slot *
      stack (heads.physicalPortSearchedV joint x v a i large) (heads.physicalPortSearchedU joint x v a i large)
    let endSlot := heads.selectedRouteEnd joint (fun _ : Unit => x) (fun _ => finish)
      (fun _ => sector) (fun _ => live) s (fun _ => shape) k (fun _ => same) positive (fun _ => unit) ()
    (endSlot.U.map (θ x).toRingHom = (if finish.2 then B₀ᵀ else A₀).submatrix idx f.symm) ∧
    (endSlot.V.map (θ x).toRingHom = (if finish.2 then A₀ᵀ else B₀).submatrix f.symm idx) := by
  subst u
  have frm := heads.selectedFrameUV_from_local joint x v a i large s sh
    ((S x).formalWire finish) sector ew ej live shape
  exact heads.selectedRouteEnd_local joint (fun _ : Unit => x)
    (fun _ => finish) (fun _ => sector) (fun _ => live) s (fun _ => shape) k
    (fun _ => same) positive (fun _ => unit)
    (A := (item₀ i).L.T (a i)) (serial i) (heads.gaugePortLetter joint x v a i large s sh)
    (heads.gaugePortWord joint x v a i large s sh) (heads.gaugePortWord_at joint x v a i large s sh)
    (heads.gaugePortWord_padding joint x v a i large s sh)
    (fun _ => heads.physicalPortSearchedU joint x v a i large)
    (fun _ => heads.physicalPortSearchedV joint x v a i large)
    frm.1 frm.2 slot order ()

theorem gaugePortLetter_trans {A B₀ C E₁ E₂ R : Type} (e₀ : A ≃ B₀) (g : B₀ ≃ C)
    {h₁ : C = E₁} {h₂ : E₁ = R} {h₃ : C = E₂} {h₄ : E₂ = R} :
    ((e₀.trans (g.trans (Equiv.cast h₁))).trans (Equiv.cast h₂)) =
      ((e₀.trans (g.trans (Equiv.cast h₃))).trans (Equiv.cast h₄)) := by
  ext x₀
  simp only [Equiv.trans_apply,Equiv.cast_apply,cast_cast]

end Holant.Oracle.Modular.TerminalProjectors
