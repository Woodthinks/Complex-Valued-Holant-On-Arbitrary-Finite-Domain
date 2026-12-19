import Holant.ScalarFlat

/-! Removing a full label. Common columns of the normalized table
agree on their support. The resulting average is available by wiring. -/
set_option autoImplicit false
noncomputable section
namespace Holant.ClassicalSum
open Finset Transitions
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq
namespace Scalar
variable {σ I : Type} {D : σ → Type} [∀ t, Fintype (D t)]
    [Fintype I] [DecidableEq I] {s : I → σ} {T : Family D}
    {f g : Tuple D s → ℂ}


def Depends (J : Finset I) (f : Tuple D s → ℂ) :=
  ∀ x y, (∀ j ∈ J, x j = y j) → f x = f y

def mass (i : I) (f : Tuple D s → ℂ) (x : Tuple D s) : ℂ :=
  ∑ a : D (s i), if f (loc i a x) ≠ 0 then 1 else 0

def peel (i : I) (f : Tuple D s → ℂ) (x : Tuple D s) :=
  (∑ a : D (s i), f (loc i a x) / row i f (loc i a x)) / mass i f x

variable (i : I)

theorem peel_has (hf : T.has s f) : T.has s (peel i f) :=
  division (T.sum (division hf (row_has i hf)) i) (T.sum (T.indicator hf) i)

omit [Fintype I] in
theorem mass_ne {x : Tuple D s} (hx : f x ≠ 0) : mass i f x ≠ 0 := by
  let U := Finset.univ.filter fun a => f (loc i a x) ≠ 0
  have hp : 0 < U.card := card_pos.mpr ⟨x i, by simp [U,same_loc,hx]⟩
  have he : mass i f x = (U.card : ℂ) := by
    rw [mass,← Finset.sum_filter]
    simp [U]
  rw [he]
  exact Nat.cast_ne_zero.mpr hp.ne'

theorem peel_spec (h : FlatRows i f) (hr : ∀ y, row i f y ≠ 0)
    {x : Tuple D s} (hx : f x ≠ 0) :
    peel i f x = f x / row i f x := by
  rw [peel,div_eq_iff (mass_ne i hx),mass,mul_sum]
  apply sum_congr rfl
  intro a _
  split
  · next ha =>
    rw [mul_one,div_eq_div_iff (hr _) (hr _)]
    apply h.ratio i ha hx
    intro j hj
    simp [loc,hj]
  next ha => rw [not_ne_iff.mp ha,zero_div,mul_zero]

theorem peel_full (h : FlatRows i f) (hr : ∀ y, row i f y ≠ 0) (hf : Full f) :
    Full (peel i f) := by
  intro j a
  obtain ⟨x,hx,he⟩ := hf j a
  exact ⟨x,hx,by rw [peel_spec i h hr he]; exact div_ne_zero he (hr x)⟩

theorem peel_dep {J : Finset I} (h : Depends (insert i J) f) :
    Depends J (peel i f) := by
  intro x y he
  have hf (a : D (s i)) : f (loc i a x) = f (loc i a y) := by
    apply h
    intro j hj
    by_cases e : j = i
    · subst j; simp [loc]
    simp [loc,e,he j ((mem_insert.mp hj).resolve_left e)]
  have hr (a : D (s i)) : row i f (loc i a x) = row i f (loc i a y) :=
    single_row i _ _ (by simp [loc])
  simp only [peel,mass,hf,hr]

end Scalar
end Holant.ClassicalSum
