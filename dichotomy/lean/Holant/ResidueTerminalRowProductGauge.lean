import Holant.ResidueTerminalPortBase
import Holant.ResidueTerminalGaugeProject

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
  Oracle.Chart.JointFrame Oracle.Chart.Weyl Descent Many.Restart Pauli Pauli.Sites.Selection Change
open Channel.Filtration.Physical Channel.Filtration.Controlled Channel.Filtration.ReplayOp
open scoped Classical
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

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
local notation "m" => (model x)
local notation "n" => (model x).model
local notation "pin" => (Many.ends (G x))

private theorem rect_inv {k E R : Type} [Field k] [Fintype R] {l r : DecidableEq E}
    {X : Matrix E R k} {Y : Matrix R E k}
    (h : X * Y = @OfNat.ofNat _ 1 (@One.toOfNat1 _ (@Matrix.one E k l _ _))) :
    X * Y = @OfNat.ofNat _ 1 (@One.toOfNat1 _ (@Matrix.one E k r _ _)) := by
  cases Subsingleton.elim l r
  exact h

set_option maxHeartbeats 1800000 in
omit [(x : X) → Fintype (J x)] in
/-- The product gauge relates the actual residue book row to the
searched frame on all physical slots simultaneously. -/
theorem physical_row_product_gauge (v : Fin (G x).vertices) (a : (W).LabelsAt v)
    (large : d ^ 2 < p x) :
    ∃ (c : Ω x) (H H' : ∀ q : (W).Positions v,
      Matrix ((W).Row v a q) ((W).Row v a q) (Ω x)),
      c ≠ 0 ∧ (∀ q,H q * H' q = 1) ∧ (∀ q,H' q * H q = 1) ∧
      (fun z : Config ((W).Row v a) =>
        portCompress (fun i => dual pin v i)
          (fun i => heads.physicalPortSearchedU joint x v a i large)
          (fun i => heads.physicalPortSearchedV joint x v a i large)
          (algebraMap (K x) (Ω x) ∘ (S x).table v)
          (Slot.Array.group ((W).grids v) a z)) =
      c • (kron H *ᵥ (fun z => Descent.reduce (n).place (n).actualPrimal v ((B).word v a z))) ∧
      ∃ (localc : ports (G x) v → Ω x)
        (X Z : ∀ i : ports (G x) v,∀ t : ((W).item ⟨v,i⟩).L.I,
          Matrix (((W).item ⟨v,i⟩).L.T (a i) t) (((W).item ⟨v,i⟩).L.T (a i) t) (Ω x)),
        (∀ i,localc i ≠ 0) ∧ (∀ i t,X i t * Z i t = 1) ∧ (∀ i t,Z i t * X i t = 1) ∧
        (∀ i,heads.physicalPortSearchedV joint x v a i large * heads.physicalPortMaskU x v a i =
          localc i • kron (X i)) ∧
        (∀ i,heads.physicalPortMaskV x v a i * heads.physicalPortSearchedU joint x v a i large =
          (localc i)⁻¹ • kron (Z i)) ∧
        (∀ i t,stack (heads.physicalPortSearchedU joint x v a i large)
              (heads.physicalPortSearchedV joint x v a i large) *
              slotEmbedding (K := Ω x) (A := ((W).item ⟨v,i⟩).L.T (a i)) t =
            (stack (heads.physicalPortMaskU x v a i) (heads.physicalPortMaskV x v a i) *
              slotEmbedding (K := Ω x) (A := ((W).item ⟨v,i⟩).L.T (a i)) t) *
              stack (Z i t) (X i t) ∧
          slotReadback (K := Ω x) (A := ((W).item ⟨v,i⟩).L.T (a i)) t * stack (heads.physicalPortSearchedV joint x v a i large)
              (heads.physicalPortSearchedU joint x v a i large) =
            stack (X i t) (Z i t) *
              (slotReadback (K := Ω x) (A := ((W).item ⟨v,i⟩).L.T (a i)) t *
                stack (heads.physicalPortMaskV x v a i) (heads.physicalPortMaskU x v a i))) ∧
        (∀ i t,H ⟨i,t⟩ = if dual pin v i then (Z i t)ᵀ else X i t) ∧
        (∀ i t,H' ⟨i,t⟩ = if dual pin v i then (X i t)ᵀ else Z i t) := by
  let U := heads.physicalBaseU x v a
  let V := heads.physicalBaseV x v a
  let Y := fun i => heads.physicalPortSearchedU joint x v a i large
  let Z := fun i => heads.physicalPortSearchedV joint x v a i large
  let g := fun i => (m).gauge (edge pin v i)
  let P := fun i => U i * V i
  have vu (i) : V i * U i = 1 := inc_left (PartialGrid.slot ((B).loc ⟨v,i⟩) (a i))
  have frames (i) : Y i * Z i = (g i).val * P i * (g i).inv ∧ Z i * Y i = 1 := by
    let w := localHead (T := T) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) (G := G) x v i
    let j := heads.localBlockEquiv x v i (a i)
    let state : Book.Active (fun u => heads.P u j.val) := ⟨w,j.property⟩
    let read := (Equiv.cast (congrArg ShapeWord (heads.selectedShape_eq_geometric joint w j large))).symm
    let R := inc (Ω x) (PartialGrid.slot ((model x).model.placement.plan.loc w.2) (heads.tag w j))
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,fit₀,fit₁⟩ := heads.physical_searched_joint_gauge joint w j large
    have eqn := gauge_pull_projects (heads.portWords x v i (a i))
      (paddedWordEquiv (heads.numberedSlots w) (heads.geometricSlot_le w j)) read
      (((model x).gauge w.2).val * R) (Rᵀ * ((model x).gauge w.2).inv)
      (((joint.books j.val).U state).map (θ x).toRingHom)
      (((joint.books j.val).V state).map (θ x).toRingHom)
      (fit₁.project.trans fit₀.project.symm) (rect_inv fit₁.inverse)
    refine ⟨?_,rect_inv eqn.2⟩
    have same : Y i * Z i = heads.physicalPortMaskU x v a i * heads.physicalPortMaskV x v a i :=
      eqn.1
    have factor := heads.physical_mask_frame_factors x v a i
    rw [same,factor.1,factor.2]
    simp only [P,g,U,V,Matrix.mul_assoc]
  choose c X Z' live xz zx forward backward route using
    fun i => heads.physical_port_joint_gauge joint x v a i large
  have factors (i) := heads.physical_mask_frame_factors x v a i
  have forward' (i) : Z i * ((g i).val * U i) = c i • kron (X i) := by
    simpa [Y,Z,U,V,g,(factors i).1] using forward i
  have backward' (i) : (V i * (g i).inv) * Y i = (c i)⁻¹ • kron (Z' i) := by
    simpa [Y,Z,U,V,g,(factors i).2] using backward i
  obtain ⟨scalar,H,H',scalarLive,hH,hH',tensor,oriented,orientedBack⟩ := portCompress_product_gauge
    (fun i => dual pin v i) g U V Y Z P (fun _ => rfl) (fun i => rect_inv (vu i)) (fun i => (frames i).1)
    (fun i => rect_inv (frames i).2) c live X Z' (fun i j => rect_inv (xz i j))
    (fun i j => rect_inv (zx i j))
    forward' backward' ((m).scale v) ((m).scaleLive v) (Descent.reduce (n).place (n).actualPrimal v)
  refine ⟨scalar,H,H',scalarLive,fun r => rect_inv (hH r),fun r => rect_inv (hH' r),?_,c,X,Z',live,xz,zx,forward,backward,route,oriented,orientedBack⟩
  have input := (m).native_input v
  have input' : algebraMap (K x) (Ω x) ∘ (S x).table v =
      (m).scale v • (kron (portGauge (fun i => dual pin v i) g) *ᵥ Descent.reduce (n).place (n).actualPrimal v) := by
    refine input.trans ?_
    have eq : Local.plain (Physical.atVertex pin (m).gauge v) =
        portGauge (fun i => dual pin v i) g := by
      funext i
      cases dec : Physical.dual pin v i <;> simp only [Local.plain,Physical.atVertex,portGauge,
        g,dec,Bool.false_eq_true,ite_false,ite_true]
      all_goals rfl
    rw [eq]
    rfl
  funext word
  refine (congrArg (fun T => portCompress (fun i => dual pin v i) Y Z T
    (Slot.Array.group ((W).grids v) a word)) input').trans ?_
  have eval := congrFun tensor word
  have read (z : Config ((W).Row v a)) : portCompress (fun i => dual pin v i) U V
      (Descent.reduce (n).place (n).actualPrimal v) (Slot.Array.group ((W).grids v) a z) =
        Descent.reduce (n).place (n).actualPrimal v ((B).word v a z) := by
    unfold portCompress Matrix.mulVec dotProduct
    rw [Finset.sum_eq_single ((B).word v a z)]
    · have diag : Weyl.kron (portWrite (fun i => dual pin v i) U V)
          (Slot.Array.group ((W).grids v) a z) ((B).word v a z) = 1 := by
        unfold Weyl.kron
        rw [Matrix.of_apply]
        apply Finset.prod_eq_one
        intro i _
        simp only [portWrite,V,physicalBaseV,U,ite_self]
        change (if (B).word v a z i = (B).word v a z i then (1 : Ω x) else 0) = 1
        exact ite_eq_left rfl
      exact (congrArg (fun b => b * Descent.reduce (n).place (n).actualPrimal v ((B).word v a z)) diag).trans (one_mul _)
    · intro other _ different
      obtain ⟨i,hi⟩ := Function.ne_iff.mp different
      have zero : kron (portWrite (fun i => dual pin v i) U V)
          (Slot.Array.group ((W).grids v) a z) other = 0 := by
        unfold Weyl.kron
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp only [portWrite,V,physicalBaseV,U,ite_self]
        change (if other i = (B).word v a z i then (1 : Ω x) else 0) = 0
        exact ite_eq_right hi
      exact (congrArg (fun b => b * Descent.reduce (n).place (n).actualPrimal v other) zero).trans (zero_mul _)
    · intro absent
      exact (absent (Finset.mem_univ _)).elim
  exact eval.trans (congrArg (fun g => (scalar • (Weyl.kron H *ᵥ g)) word) (funext read))

end Holant.Oracle.Modular.TerminalProjectors
