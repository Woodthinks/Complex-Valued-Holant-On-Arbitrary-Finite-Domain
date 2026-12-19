import Holant.MachineMatrixUnits

/-!
# Spectrum of the reshuffled trace projector

On each paired block the partial exchange squares to the identity.
The square of the full normalized tensor thus measures the reciprocal
square of the spectator dimension.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Pieces
open Matrix Finset
open scoped Kronecker
variable {I X k : Type} [Fintype I] [Fintype X] [Field k]
  {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {D : ∀ i, A i → A i → Matrix X X k} {m : I → ℕ}
  (h : Pieces D m)
include h

omit [Fintype I] in
theorem off (i j : I) (ne : i ≠ j) : part D i * part D j = 0 := by
  simp only [part,Matrix.sum_mul,Matrix.mul_sum,← Matrix.mul_kronecker_mul,
    h.cross _ _ ne,Matrix.zero_kronecker,Finset.sum_const_zero]

omit [Fintype I] in
theorem row (i : I) (a b : A i) :
    (D i a b ⊗ₖ D i b a) * part D i = D i a a ⊗ₖ D i b b := by
  rw [part,Matrix.mul_sum,sum_eq_single_of_mem b (mem_univ b)]
  · rw [Matrix.mul_sum,sum_eq_single_of_mem a (mem_univ a),← Matrix.mul_kronecker_mul,
      h.unit,h.unit,ite_eq_left rfl,ite_eq_left rfl]
    intro t _ ht
    rw [← Matrix.mul_kronecker_mul,h.unit i b a t b,ite_eq_right (Ne.symm ht),Matrix.kronecker_zero]
  intro u _ hu
  rw [Matrix.mul_sum]
  exact sum_eq_zero fun t _ => by
    rw [← Matrix.mul_kronecker_mul,h.unit i a b u t,ite_eq_right (Ne.symm hu),Matrix.zero_kronecker]

omit [Fintype I] in
theorem square (i : I) : part D i * part D i = block D i ⊗ₖ block D i := by
  conv_lhs => lhs; rw [part]
  simp only [Matrix.sum_mul,h.row]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [block, Matrix.sum_apply,Matrix.kronecker_apply,sum_mul,mul_sum]
  exact sum_comm

omit [Fintype I] in
theorem cube (i : I) : part D i * (part D i * part D i) = part D i := by
  have e (a b : A i) : block D i * D i a b = D i a b := by
    rw [block,Matrix.sum_mul,sum_eq_single_of_mem a (mem_univ a),h.unit,ite_eq_left rfl]
    exact fun c _ hc => by rw [h.unit,ite_eq_right hc]
  rw [← Matrix.mul_assoc,h.square,part]
  simp only [Matrix.mul_sum,← Matrix.mul_kronecker_mul,e]

theorem component (c : I → k) (i : I) :
    (∑ j, c j • part D j) * part D i = c i • (part D i * part D i) := by
  rw [Matrix.sum_mul,sum_eq_single_of_mem i (mem_univ i),Matrix.smul_mul]
  exact fun j _ hj => by rw [Matrix.smul_mul,h.off j i hj,smul_zero]

theorem spectral (i : I) :
    (normalized D m * normalized D m) * part D i = ((m i : k)⁻¹ ^ 2) • part D i := by
  let c := fun i => (m i : k)⁻¹
  change (∑ j, c j • part D j) * (∑ j, c j • part D j) * part D i = (c i ^ 2) • part D i
  rw [Matrix.mul_assoc,h.component,Matrix.mul_smul,← Matrix.mul_assoc,h.component,
    Matrix.smul_mul,Matrix.mul_assoc,h.cube,smul_smul,pow_two]

theorem swapped : swap D * swap D = equal D := by
  classical
  unfold swap equal
  rw [Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum,sum_eq_single_of_mem i (mem_univ i),h.square]
  exact fun j _ he => h.off i j he.symm

end Holant.Oracle.Chart.Pieces
