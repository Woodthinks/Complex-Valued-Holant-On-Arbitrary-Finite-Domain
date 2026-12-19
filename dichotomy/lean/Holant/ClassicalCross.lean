import Holant.ClassicalPhysical

/-!
# Filtered Gram matrices as physical returns

The Gram matrix of all contraction slices uses two copies of the joint
density and a trace of the common leg. Paired inverse square roots
implement the two support filters. The support power of the result is
the first-change register used in the structural argument.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Physical

open Register Mixing

variable {C D X Y Z : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] {A : Bundle C} {S : Set (Gate A D)}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {P : Placement C D X} {Q : Placement C D Y} {T : Placement C D Z} (H : Physical S)

def three (P : Placement C D X) (Q : Placement C D Y) :
    ∀ i, Placement C D (Register.space X Y i)
  | .output => P
  | .reversed => P.dual
  | .input => Q

include H in
theorem overlap {R : Op (X × Y)} (hR : R.IsHermitian)
    (h : (P.pair Q).Allows S R) : (matrices P).Allows S (network R * (network R)ᴴ) := by
  let Γ := Placement.returns (three P Q) H.identity H.ports H.adjoint
  let a := output X Y
  let b := input X Y
  have hm : R ∈ Γ.gates (a.pair b) := h
  have he := wire_overlap hR (Matrix.conjTranspose_one (n := Y) (α := ℂ))
  simp only [paired,Matrix.conjTranspose_one,Matrix.transpose_one,Matrix.one_kronecker_one,
    Matrix.one_mul,Matrix.mul_one] at he
  rw [he,undo_shuffle]
  have hf : (P.pair P).Allows S (left (firstThird X R * lastTwo X R)) :=
    Γ.trace _ (Γ.mul _ (TypedReturns.firstThird_mem a hm) _ (TypedReturns.lastTwo_mem a hm))
  have ho : (P.pair P.dual).Allows S 1 := Placement.allows_one H.identity H.ports
  exact (hf.mul ho.turn).reverse

include H in
theorem supported_power {R : Op X} (hr : R.PosSemidef) (h : P.Allows S R) (t : ℝ) :
    P.Allows S (powerAt hr t) := by
  have hc : (H.returns P).Closed :=
    Placement.returns_closed (ends P) H.identity H.ports H.adjoint
  exact hc.hull_powers (a := tag X false) h (powerAt_hull hr t)

include H in
theorem paired_root {R : Op X} (hr : R.PosDef) (h : P.Allows S R) :
    (matrices P).Allows S (paired (root R)⁻¹ (root R)⁻¹) := by
  have hu : P.Allows S (root R)⁻¹ := by
    rw [← powerAt_inv_root hr]
    exact H.supported_power _ h _
  rw [paired,Matrix.conjTranspose_nonsing_inv,root_star,← reverse_pair]
  exact (hu.pair hu).reverse

theorem columns {R : Op ((X × Y) × Z)} {H : Op X} {G : Op Y}
    (hf : ((H ⊗ₖ G)⁻¹)ᴴ = (H ⊗ₖ G)⁻¹) :
    Change.columns R H G =
      (paired (H ⊗ₖ G)⁻¹ (H ⊗ₖ G)⁻¹ * network R).submatrix
        (weave X X Y Y) (Equiv.refl (Z × Z)) := by
  apply Matrix.mulVec_injective
  funext v
  have he : network R *ᵥ v = pack (contraction R (flatten.symm v)) := by
    funext ⟨x,y⟩
    change (∑ p : Z × Z, R (x,p.1) (y,p.2) * v p) =
      ∑ b, ∑ a, R (x,a) (y,b) * v (a,b)
    rw [Fintype.sum_prod_type,Finset.sum_comm]
  rw [Change.columns,LinearMap.toMatrix'_mulVec,Matrix.submatrix_mulVec_equiv]
  change _ = (((paired (H ⊗ₖ G)⁻¹ (H ⊗ₖ G)⁻¹ * network R) *ᵥ v) ∘ weave X X Y Y)
  rw [← Matrix.mulVec_mulVec,he,paired_action,hf]
  rfl

theorem gram_matrix {R : Op ((X × Y) × Z)} {H : Op X} {G : Op Y}
    (hf : ((H ⊗ₖ G)⁻¹)ᴴ = (H ⊗ₖ G)⁻¹) :
    Change.positive R H G =
      (expand (paired (H ⊗ₖ G)⁻¹ (H ⊗ₖ G)⁻¹) (network R * (network R)ᴴ)).submatrix
        (weave X X Y Y) (weave X X Y Y) := by
  rw [Change.positive,columns hf,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_mul,Channel.expand]
  simp only [Matrix.mul_assoc]

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem dual_pair (P : Placement C D X) (Q : Placement C D Y) :
    (P.pair Q).dual = P.dual.pair Q.dual := by
  unfold Placement.dual Placement.pair
  congr 1
  funext c i
  cases i <;> rfl

abbrev carriers (X Y : Type) : Bool × Bool → Type
  | (false,_) => X
  | (true,_) => Y

def positions (P : Placement C D X) (Q : Placement C D Y) :
    ∀ k, Placement C D (carriers X Y k)
  | (false,false) => P
  | (false,true) => P.dual
  | (true,false) => Q
  | (true,true) => Q.dual

abbrev position (X Y : Type) (k : Bool × Bool) := Mixing.Tag.atom (B := carriers X Y) k

include H in
omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem group_pairs {M : Op ((X × Y) × (X × Y))}
    (h : (matrices (P.pair Q)).Allows S M) :
    ((matrices P).pair (matrices Q)).Allows S
      (M.submatrix (weave X X Y Y) (weave X X Y Y)) := by
  unfold matrices at h
  rw [dual_pair] at h
  let Γ := Placement.returns (positions P Q) H.identity H.ports H.adjoint
  let g := position X Y
  exact Γ.order (weave_layout (g (false,false)) (g (false,true))
    (g (true,false)) (g (true,true))) _ h

include H in
theorem filtered {R : Op ((X × Y) × Z)} (hr : R.PosSemidef)
    (h : ((P.pair Q).pair T).Allows S R)
    {L : Op X} {M : Op Y} (hl : L.PosDef) (hm : M.PosDef) (hp : left R = L ⊗ₖ M) :
    ((matrices P).pair (matrices Q)).Allows S (Change.positive R (root L) (root M)) := by
  have hk : (left R).PosDef := hp.symm ▸ hl.kronecker hm
  have he : root (left R) = root L ⊗ₖ root M := by
    apply (CFC.sqrt_eq_iff _ _ hk.posSemidef.nonneg
      ((root_psd L).kronecker (root_psd M)).nonneg).mpr
    rw [← Matrix.mul_kronecker_mul,root_sq hl.posSemidef,root_sq hm.posSemidef,hp]
  have hf : ((root L ⊗ₖ root M)⁻¹)ᴴ = (root L ⊗ₖ root M)⁻¹ := by
    rw [← he,Matrix.conjTranspose_nonsing_inv,root_star]
  rw [gram_matrix hf,← he]
  apply H.group_pairs
  have hx := H.paired_root hk h.left
  exact (hx.mul (H.overlap hr.isHermitian h)).mul (hx.adjoint H.adjoint)

include H in
theorem registered {R : Op ((X × Y) × Z)} (hr : R.PosSemidef)
    (h : ((P.pair Q).pair T).Allows S R)
    {L : Op X} {M : Op Y} (hl : L.PosDef) (hm : M.PosDef) (hp : left R = L ⊗ₖ M) :
    ((matrices P).pair (matrices Q)).Allows S (Change.register R (root L) (root M)) :=
  H.supported_power _ (H.filtered hr h hl hm hp) 0


end Physical

end Holant.Pauli

