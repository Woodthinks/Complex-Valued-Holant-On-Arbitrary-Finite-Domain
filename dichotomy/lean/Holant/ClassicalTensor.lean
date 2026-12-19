import Holant.ClassicalLinked

/-!
# Tensor products of projective group bases

The product construction keeps the two group coordinates distinct.
Matrix coordinates on a product are related by the permutation that
collects a ket and a dual position from each factor.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker

namespace Projective

variable {X Y G H : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype G] [AddCommGroup G]

theorem trace_basis (U : G → Op X) (hu : ∀ g, (U g)ᴴ * U g = 1)
    (ho : ∀ x y, x ≠ y → trace ((U x)ᴴ * U y) = 0)
    (hc : Fintype.card G = Fintype.card X ^ 2) :
    ∃ E : Module.Basis G ℂ (Op X), ∀ g, E g = U g := by
  classical
  have hl : LinearIndependent ℂ U := by
    rw [Fintype.linearIndependent_iff]
    intro c h i
    have he := congrArg (fun A => trace ((U i)ᴴ * A)) h
    simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,
      Matrix.mul_zero,Matrix.trace_zero,smul_eq_mul] at he
    rw [Finset.sum_eq_single i] at he
    · rw [hu,Matrix.trace_one] at he
      exact (mul_eq_zero.mp he).resolve_right (Splitting.card_ne (X := X))
    · intro j _ hj
      rw [ho i j hj.symm,mul_zero]
    exact fun h => (h (Finset.mem_univ i)).elim
  have hd : Fintype.card G = Module.finrank ℂ (Op X) := by
    rw [hc,Module.finrank_matrix,Module.finrank_self,mul_one,pow_two]
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hl hd,by intro i; simp⟩

def trivial (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] [Subsingleton X] :
    Projective X (Fin 1) where
  U _ := 1
  unit _ := by simp
  closed _ _ := ⟨1,one_ne_zero,by simp⟩
  off g h := (h (Subsingleton.elim g 0)).elim
  basis := trace_basis _ (fun _ => by simp) (fun x y h => (h (Subsingleton.elim x y)).elim)
    (by simp [Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary X,fun _ => Subsingleton.elim _ _⟩])

variable [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype H] [AddCommGroup H]
  (T : Projective X G) (V : Projective Y H)

omit [Nonempty X] [Nonempty Y] in
theorem tensor_unit (p : G × H) :
    (T.U p.1 ⊗ₖ V.U p.2)ᴴ * (T.U p.1 ⊗ₖ V.U p.2) = 1 := by
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,T.unit,V.unit,
    Matrix.one_kronecker_one]

def tensor : Projective (X × Y) (G × H) where
  U p := T.U p.1 ⊗ₖ V.U p.2
  unit := T.tensor_unit V
  closed p q := by
    obtain ⟨c,hc,he⟩ := T.closed p.1 q.1
    obtain ⟨d,hd,hf⟩ := V.closed p.2 q.2
    refine ⟨c*d,mul_ne_zero hc hd,?_⟩
    rw [← Matrix.mul_kronecker_mul,he,hf,Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul]
    rfl
  off p hp := by
    rw [Matrix.trace_kronecker]
    by_cases h : p.1 = 0
    · rw [V.off _ (fun hv => hp (Prod.ext h hv)),mul_zero]
    rw [T.off _ h,zero_mul]
  basis := trace_basis _ (T.tensor_unit V) (by
    intro p q hp
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,Matrix.trace_kronecker]
    by_cases h : p.1 = q.1
    · rw [V.orthogonal (fun hv => hp (Prod.ext h hv)),mul_zero]
    rw [T.orthogonal h,zero_mul]) (by
      rw [Fintype.card_prod,Fintype.card_prod,T.cardinality,V.cardinality,mul_pow])

theorem tensor_line (p : G × H) :
    (T.tensor V).lineProjector p =
      ((T.lineProjector p.1) ⊗ₖ (V.lineProjector p.2)).submatrix
        (Mixing.weave X Y X Y) (Mixing.weave X Y X Y) := by
  ext ⟨⟨x,y⟩,⟨u,v⟩⟩ ⟨⟨x',y'⟩,⟨u',v'⟩⟩
  change (Fintype.card (X × Y) : ℂ)⁻¹ *
      ((T.U p.1 x u * V.U p.2 y v) * star (T.U p.1 x' u' * V.U p.2 y' v')) =
    ((Fintype.card X : ℂ)⁻¹ * (T.U p.1 x u * star (T.U p.1 x' u'))) *
      ((Fintype.card Y : ℂ)⁻¹ * (V.U p.2 y v * star (V.U p.2 y' v')))
  rw [Fintype.card_prod,Nat.cast_mul,mul_inv,star_mul]
  ring

theorem tensor_control :
    Register.control (T.tensor V).lineProjector (T.tensor V).lineProjector =
      (Register.control (Triangle.together T.lineProjector V.lineProjector)
        (Triangle.together T.lineProjector V.lineProjector)).submatrix
          ((Mixing.weave X Y X Y).prodCongr (Mixing.weave X Y X Y))
          ((Mixing.weave X Y X Y).prodCongr (Mixing.weave X Y X Y)) := by
  ext p q
  simp only [Register.control,T.tensor_line,Triangle.together,Matrix.sum_apply,
    Matrix.submatrix_apply]
  rfl

end Projective

end Holant.Pauli

