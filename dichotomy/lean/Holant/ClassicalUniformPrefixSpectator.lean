import Holant.ClassicalUniformPrefixSaturated

/-! Every nonzero vector in the doubled support of a saturated
marginal has full left Schmidt rank. A projector fixing it on the
first matrix space is the identity. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change
open Matrix Channel Mixing
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X Y A : Type} [Fintype X] [Fintype Y] [Fintype A]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A]


def spectatorView (V : Matrix (X × Y) A ℂ) (z : A × A → ℂ) : Matrix (X × X) (Y × Y) ℂ :=
  Matrix.of fun x y => (paired V V *ᵥ z) (weave X X Y Y (x,y))

def spectatorCode (z : A × A → ℂ) : Matrix ((X × A) × (X × A)) (X × X) ℂ :=
  Matrix.of fun i x => if (i.1.1,i.2.1) = x then z (i.1.2,i.2.2) else 0

omit [Fintype Y] [DecidableEq Y] [DecidableEq A] in
theorem spectator_view_transpose (V : Matrix (X × Y) A ℂ) (z : A × A → ℂ) :
    (spectatorView V z)ᵀ = paired (spectatorColumns V) (spectatorColumns V) * spectatorCode z := by
  ext ⟨y,y'⟩ ⟨x,x'⟩
  change (∑ a : A × A, paired V V ((x,y),(x',y')) a * z a) = _
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
  symm
  rw [Fintype.sum_prod_type,Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type,Finset.sum_eq_single x']
    · refine Finset.sum_congr rfl fun a' _ => ?_
      simp only [spectatorCode,Matrix.of_apply,ite_true]
      rfl
    · intro b _ wrong
      simp [spectatorCode,wrong]
    · simp
  · intro b _ wrong
    simp [spectatorCode,wrong]
  · simp

omit [DecidableEq Y] in
theorem spectator_projection (V : Matrix (X × Y) A ℂ) (T : Matrix (X × A) Y ℂ)
    (inverse : T * spectatorColumns V = 1) (z : A × A → ℂ) (nz : z ≠ 0)
    (P : Op (X × X)) (fixed : P * spectatorView V z = spectatorView V z) : P = 1 := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp nz
  have h := congrArg (fun R => paired T T * Rᵀ) fixed
  rw [Matrix.transpose_mul,← Matrix.mul_assoc,spectator_view_transpose,← Matrix.mul_assoc,
    paired_mul,inverse,paired,Matrix.conjTranspose_one,Matrix.transpose_one,
    Matrix.one_kronecker_one,Matrix.one_mul] at h
  ext ⟨x,x'⟩ y
  have entry := congrFun (congrFun h ((y.1,a.1),(y.2,a.2))) (x,x')
  apply mul_left_cancel₀ (show z a ≠ 0 from ha)
  simpa [Matrix.mul_apply,spectatorCode,Matrix.one_apply,eq_comm] using entry

theorem spectator_stabilizer (V : Matrix (X × Y) A ℂ) (D : Op A)
    (sat : (right (expand V D)).rank = Fintype.card X * Fintype.card A)
    (R : Matrix (X × X) (Y × Y) ℂ) (ne : R ≠ 0)
    (supported : ∃ z,R = spectatorView V z) (P : Op (X × X)) (fixed : P * R = R) : P = 1 := by
  obtain ⟨z,rfl⟩ := supported
  obtain ⟨T,hinv⟩ := spectator_columns_inverse V D sat
  apply spectator_projection V T hinv z _ P fixed
  intro h
  subst z
  exact ne (by ext i j; simp [spectatorView])

end Holant.Pauli.Change
