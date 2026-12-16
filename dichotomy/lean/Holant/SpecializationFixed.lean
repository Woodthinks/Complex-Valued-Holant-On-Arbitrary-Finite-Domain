import Holant.SpecializationComplex
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Order.Filter.Finite

/-! Fixed algebraic scalars and finite polynomial expressions. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Specialization
open Filter Polynomial
open scoped Topology

theorem sub_nat (n : ℕ) : ∀ᶠ k in along, sub k (n : ℂ) = (n : ℂ) := by
  induction n with
  | zero => simpa using sub_zero
  | succ n ih =>
    filter_upwards [ih,sub_add (n : ℂ) 1,sub_one] with k h e g
    rw [Nat.cast_succ,e,h,g]

theorem sub_int (n : ℤ) : ∀ᶠ k in along, sub k (n : ℂ) = (n : ℂ) := by
  cases n with
  | ofNat n => simpa using sub_nat n
  | negSucc n =>
    filter_upwards [sub_neg ((n+1 : ℕ) : ℂ),sub_nat (n+1)] with k h e
    simpa only [Int.cast_negSucc,Nat.cast_add,Nat.cast_one] using h.trans (congrArg Neg.neg e)

theorem sub_rat (r : ℚ) : ∀ᶠ k in along, sub k (r : ℂ) = (r : ℂ) := by
  have h : (r:ℂ) * r.den = r.num := by
    rw [Rat.cast_def,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr r.den_ne_zero)]
  filter_upwards [sub_int r.num,sub_nat r.den,sub_mul (r:ℂ) r.den] with k a b c
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr r.den_ne_zero : (r.den:ℂ) ≠ 0)
  rw [h,a] at c
  rw [b] at c
  exact c.symm.trans h.symm

theorem sub_eval (p : ℚ[X]) (z : ℂ) :
    ∀ᶠ k in along, sub k (aeval z p) = aeval (sub k z) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    filter_upwards [hp,hq,sub_add (aeval z p) (aeval z q)] with k h g e
    rw [map_add,e,h,g,map_add]
  | monomial n b =>
    filter_upwards [sub_rat b,sub_pow z n,sub_mul (b:ℂ) (z^n)] with k h g e
    simp only [aeval_def,eval₂_monomial,eq_ratCast,e,h,g]

theorem fixed {z : ℂ} (hz : IsAlgebraic ℚ z) :
    ∀ᶠ k in along, sub k z = z := by
  classical
  let p := minpoly ℚ z
  let q := p.map (algebraMap ℚ ℂ)
  have hq : q ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hz.isIntegral)
  have ht : ∀ᶠ k in along, sub k z ∈ q.roots := by
    filter_upwards [sub_eval p z,sub_zero] with k h g
    apply (mem_roots hq).mpr
    change (p.map _).eval (sub k z) = 0
    rw [eval_map,← aeval_def,← h,minpoly.aeval,g]
  let s := q.roots.toFinset.erase z
  have he : ∀ᶠ k in along, sub k z ∈ (s : Set ℂ)ᶜ :=
    (tends z).eventually (s.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp [s]))
  filter_upwards [ht,he] with k h g
  by_contra hn
  exact g (Finset.mem_erase.mpr ⟨hn, Multiset.mem_toFinset.mpr h⟩)

theorem sub_ne {z : ℂ} (h : z ≠ 0) : ∀ᶠ k in along, sub k z ≠ 0 :=
  (tends z).eventually_ne h

def Tracks (z : ℂ) (v : Index → ℂ) := ∀ᶠ k in along, sub k z = v k

namespace Tracks
variable {a b : ℂ} {x y : Index → ℂ}

theorem const (h : IsAlgebraic ℚ a) : Tracks a (fun _ => a) := fixed h
theorem own (a : ℂ) : Tracks a (fun k => sub k a) := Eventually.of_forall fun _ => rfl

theorem add (h : Tracks a x) (g : Tracks b y) : Tracks (a+b) (fun k => x k + y k) := by
  filter_upwards [h,g,sub_add a b] with k p q t
  rw [t,p,q]

theorem mul (h : Tracks a x) (g : Tracks b y) : Tracks (a*b) (fun k => x k * y k) := by
  filter_upwards [h,g,sub_mul a b] with k p q t
  rw [t,p,q]

theorem conj (h : Tracks a x) : Tracks (star a) (fun k => star (x k)) := by
  filter_upwards [h,sub_star a] with k p t
  rw [t,p]

theorem eq (h : Tracks a x) (g : Tracks b y) (e : a = b) : ∀ᶠ k in along, x k = y k := by
  filter_upwards [h,g] with k p q
  rw [← p,e,q]

variable {I : Type} [Fintype I] {v : I → ℂ} {w : Index → I → ℂ}

theorem sum (h : ∀ i, Tracks (v i) (fun k => w k i)) :
    Tracks (∑ i, v i) (fun k => ∑ i, w k i) := by
  filter_upwards [sub_sum v, (eventually_all.mpr h)] with k p q
  rw [p]
  exact Finset.sum_congr rfl (fun i _ => q i)

theorem prod (h : ∀ i, Tracks (v i) (fun k => w k i)) :
    Tracks (∏ i, v i) (fun k => ∏ i, w k i) := by
  filter_upwards [sub_prod v, (eventually_all.mpr h)] with k p q
  rw [p]
  exact Finset.prod_congr rfl (fun i _ => q i)

end Tracks
end Holant.Specialization
