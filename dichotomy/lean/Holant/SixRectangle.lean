import Holant.SixJoined

/-! The diagonal pivots witness both conclusions of the overlap test:
different labels decouple and each surviving block is a tensor product. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {n : ℕ} {a b c : Fin n → ℕ} {X Y Z : Type}


variable {K : Op (Arms a b)} (e : ∀ i, Fin (a i)) (f : ∀ i, Fin (b i))
    (hk : ∀ i, K (arm i (e i) (f i)) (arm i (e i) (f i)) ≠ 0)
    (hr : (network (joined K)).rank ≤ n)
include hk hr

theorem separate (i j : Fin n) (h : i ≠ j)
    (x : Fin (a i)) (y : Fin (b i)) (z : Fin (a j)) (w : Fin (b j)) :
    K (arm i x y) (arm j z w) = 0 := by
  let r : Arms a b × Arms a b := (arm i x y,arm j z w)
  have hz (k : Fin n) :
      network (joined K) (mark e f k) r = 0 * network (joined K) (mark e f k) r := by
    rw [zero_mul]
    apply joined_off
    exact or_iff_not_imp_left.mpr fun hl hu =>
      h (Eq.trans (not_not.mp hl).symm hu)
  have he := pivot_columns _ (marked_nonzero e f hk) (marked_off e f K) hr r r 0 hz r
  rw [zero_mul] at he
  unfold r at he
  rw [joined_entry] at he
  by_contra hn
  have hi : (b i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt y.isLt))
  have hj : (b j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt w.isLt))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero hi) hn) hn) (inv_ne_zero hj) he

theorem rectangle : Rectangular K := by
  refine ⟨separate e f hk hr,?_⟩
  intro i
  let t := arm (a := a) (b := b) i (e i) (f i)
  let U (x z : Fin (a i)) := K (arm i x (f i)) (arm i z (f i))
  let V (y w : Fin (b i)) := K (arm i (e i) y) (arm i (e i) w) / K t t
  refine ⟨Matrix.of U,Matrix.of V,?_⟩
  intro x y z w
  let p : Arms a b × Arms a b := (arm i (e i) y,arm i (e i) w)
  let q : Arms a b × Arms a b := (arm i x (f i),arm i z (f i))
  have hn := hk i
  have hz (k : Fin n) :
      network (joined K) (mark e f k) p =
        V y w * network (joined K) (mark e f k) (mark e f i) := by
    by_cases hki : k = i
    · subst k
      simp only [mark,p,joined_entry,V,t]
      field_simp
    rw [marked_off e f K k i hki,mul_zero]
    exact joined_off _ _ _ _ _ (.inl hki)
  have he := pivot_columns _ (marked_nonzero e f hk) (marked_off e f K)
    hr p (mark e f i) (V y w) hz q
  have hi : (b i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt y.isLt))
  simp only [mark,p,q,joined_entry] at he
  change _ = U x z * V y w
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (inv_ne_zero hi) hn) (inv_ne_zero hi))
  unfold U
  linear_combination he

end Holant.Six
