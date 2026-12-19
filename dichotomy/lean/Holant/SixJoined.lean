import Holant.SixArms
import Holant.SixPivot

/-! Matrix entries of two consecutive partial exchanges across
an arbitrary overlap of frames. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {n : ℕ} {a b c : Fin n → ℕ} {X Y Z : Type}


variable (K : Op (Arms a b))
theorem crossing_column (j : Fin n) (u s : Fin (a j)) (v t : Fin (b j))
    (p : Arms a b × Arms a b) :
    crossing a b p (arm j u v,arm j s t) =
      if (arm j s v,arm j u t) = p then (b j : ℂ)⁻¹ else 0 := by
  rw [← crossing_star a b,conjTranspose_apply,crossing_row]
  split <;> simp

theorem joined_entry (i j : Fin n) (x z : Fin (a i)) (y w : Fin (b i))
    (u s : Fin (a j)) (v t : Fin (b j)) :
    network (joined K) (arm i x y,arm j u v) (arm i z w,arm j s t) =
      (b i : ℂ)⁻¹ * K (arm i z y) (arm j s v) * K (arm i x w) (arm j u t) * (b j : ℂ)⁻¹ := by
  change (crossing a b * (K ⊗ₖ K) * crossing a b) (arm i x y,arm i z w)
    (arm j u v,arm j s t) = _
  rw [Matrix.mul_apply]
  simp only [crossing_column,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  rw [Matrix.mul_apply]
  simp only [crossing_row,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,
    Matrix.kronecker_apply,mul_assoc]

theorem joined_off (p q r s : Arms a b) (h : p.1 ≠ r.1 ∨ q.1 ≠ s.1) :
    network (joined K) (p,q) (r,s) = 0 := by
  obtain ⟨i,x,y⟩ := p
  obtain ⟨j,u,v⟩ := q
  obtain ⟨k,z,w⟩ := r
  obtain ⟨l,c,d⟩ := s
  change (crossing a b * (K ⊗ₖ K) * crossing a b) (arm i x y,arm k z w)
    (arm j u v,arm l c d) = 0
  rcases h with h | h
  · rw [Matrix.mul_assoc,Matrix.mul_apply]
    simp only [crossing_off i k h,zero_mul,sum_const_zero]
  · rw [Matrix.mul_apply]
    have hz (p : Arms a b × Arms a b) : crossing a b p (arm j u v,arm l c d) = 0 := by
      rw [← crossing_star a b,conjTranspose_apply,crossing_off j l h,star_zero]
    simp only [hz,mul_zero,sum_const_zero]

def mark (e : ∀ i, Fin (a i)) (f : ∀ i, Fin (b i)) (i : Fin n) : Arms a b × Arms a b :=
  (arm i (e i) (f i),arm i (e i) (f i))

variable {K} (e : ∀ i, Fin (a i)) (f : ∀ i, Fin (b i))

theorem marked_nonzero (hk : ∀ i, K (arm i (e i) (f i)) (arm i (e i) (f i)) ≠ 0)
    (i : Fin n) : network (joined K) (mark e f i) (mark e f i) ≠ 0 := by
  have hn : (b i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pos_of_ne_zero
    (fun h => by have := (f i).isLt; omega)))
  unfold mark
  rw [joined_entry]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero hn) (hk i)) (hk i)) (inv_ne_zero hn)

theorem marked_off (K : Op (Arms a b)) (i j : Fin n) (h : i ≠ j) :
    network (joined K) (mark e f i) (mark e f j) = 0 :=
  joined_off K _ _ _ _ (.inl h)

end Holant.Six
