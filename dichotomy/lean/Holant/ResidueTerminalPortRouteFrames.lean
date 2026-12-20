import Holant.ResidueTerminalRowProductGauge
import Holant.ResidueTerminalMaskSlotAlong
import Holant.MachineRouteFrameSlot

/-! The physical mask and searched frames at a real incidence both
provide exact local route slots. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2500000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
  Oracle.Chart.JointFrame Oracle.Chart.Weyl Descent Many.Restart Pauli Pauli.Sites.Selection Change
open Channel.Filtration.Physical Channel.Filtration.Controlled Channel.Filtration.ReplayOp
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
  (x : X)

local notation "W" => (model x).model.scan.Selection
local notation "B" => (model x).model.placement.viewed
local notation "pin" => (Many.ends (G x))

theorem recode_frame_inverse {k E R : Type} [Field k] [Fintype R] {l r : DecidableEq E}
    {X : Matrix E R k} {Y : Matrix R E k}
    (h : X * Y = @OfNat.ofNat _ 1 (@One.toOfNat1 _ (@Matrix.one E k l _ _))) :
    X * Y = @OfNat.ofNat _ 1 (@One.toOfNat1 _ (@Matrix.one E k r _ _)) := by
  cases Subsingleton.elim l r
  exact h

private theorem inverse_coordinates {k k' E R Y : Type}
    [Field k] [Field k'] [Fintype E] [Fintype R] [DecidableEq R] [DecidableEq Y]
    (u : k →+* k') (r : Y ≃ R)
    {X : Matrix R E k} {Z : Matrix E R k} (h : X * Z = 1) :
    (X.map u).submatrix r id * (Z.map u).submatrix id r = 1 := by
  have eq := congrArg (fun A => (A.map u).submatrix r r) h
  rw [Matrix.map_mul,Matrix.map_one,Matrix.submatrix_one_equiv] at eq <;> try simp
  exact eq

omit [(x : X) → Fintype (J x)] in
theorem physicalPortMask_inverse (v : Fin (G x).vertices) (a : (W).LabelsAt v)
    (i : ports (G x) v) :
    heads.physicalPortMaskV x v a i * heads.physicalPortMaskU x v a i = 1 := by
  obtain ⟨u,v'⟩ := heads.physical_mask_frame_factors x v a i
  rw [u,v']
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((model x).gauge (edge pin v i)).inv
      ((model x).gauge (edge pin v i)).val,Units.inv_val,Matrix.one_mul]
  exact inc_left (PartialGrid.slot ((B).loc ⟨v,i⟩) (a i))

omit [(x : X) → Fintype (J x)] in
theorem physicalPortSearched_inverse (v : Fin (G x).vertices) (a : (W).LabelsAt v)
    (i : ports (G x) v) (large : d ^ 2 < p x) :
    heads.physicalPortSearchedV joint x v a i large *
      heads.physicalPortSearchedU joint x v a i large = 1 := by
  let w := localHead (T := T) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) (G := G) x v i
  let j := heads.localBlockEquiv x v i (a i)
  have inverse := ((joint.books j.val).fit ⟨w,j.property⟩).inverse
  exact recode_frame_inverse (inverse_coordinates (θ x).toRingHom
    (heads.physicalPortDigits joint x v a i large) (recode_frame_inverse inverse))

def physicalPortMaskRouteSlot (v : Fin (G x).vertices) (a : (W).LabelsAt v)
    (i : ports (G x) v) (t : ((W).item ⟨v,i⟩).L.I) (large : d < p x) :=
  frameRouteSlot (heads.physicalPortMaskU x v a i) (heads.physicalPortMaskV x v a i)
    (recode_frame_inverse (heads.physicalPortMask_inverse x v a i)) t
    (Along.rest_unit_of_embedding (PartialGrid.slot ((B).loc ⟨v,i⟩) (a i)) t large)

def physicalPortSearchedRouteSlot (v : Fin (G x).vertices) (a : (W).LabelsAt v)
    (i : ports (G x) v) (t : ((W).item ⟨v,i⟩).L.I) (large : d ^ 2 < p x) := by
  have small : d < p x := by have positive : 0 < d := Fintype.card_pos; nlinarith
  exact frameRouteSlot (heads.physicalPortSearchedU joint x v a i large)
    (heads.physicalPortSearchedV joint x v a i large)
    (recode_frame_inverse (heads.physicalPortSearched_inverse joint x v a i large)) t
    (Along.rest_unit_of_embedding (PartialGrid.slot ((B).loc ⟨v,i⟩) (a i)) t small)

end Holant.Oracle.Modular.TerminalProjectors
