import Holant.ChannelFlagProfiles
import Holant.ChannelFlagFormat
import Holant.ChannelFlagStep

/-!
# Passing to an adapted graph frame and back

The total heights, including each individual label mean, agree by a
matching of the two coordinate lists. Once the fine system is split,
the equal-height part of the original change transports its fixed
representative back to the original filtration.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Physical

open Module Finset Fiber
open scoped Classical

variable {K D C W : Type} {I : W → Type} [Field K] [Fintype D] [DecidableEq D]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  (pin : (Σ v, I v) ≃ C × Bool) (p : C → D → D)



variable {g h q : Group K C D} {w z : C → D → ℝ} {f : Input K D I}

omit [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)] in
theorem Respects.mul (hg : Respects p g) (hh : Respects p h) : Respects p (g*h) :=
  fun c => Triangular.block_mul (hg c) (hh c)

omit [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)] in
theorem Respects.inv (hg : Respects p g) : Respects p g⁻¹ :=
  fun c => ⟨(hg c).2,(hg c).1⟩

omit [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)] in
theorem Respects.core (hg : Respects p g) (h : Packed.Filtered z w g) : Respects p h.core := by
  intro c
  constructor <;> intro i j e
  · apply (hg c).1
    intro he
    change Triangular.cut (z c) (w c) (g c).val i j ≠ 0 at e
    exact e (by simp only [Triangular.cut,Matrix.of_apply,he,ite_self])
  · apply (hg c).2
    intro he
    change Triangular.cut (w c) (z c) (g c).inv i j ≠ 0 at e
    exact e (by simp only [Triangular.cut,Matrix.of_apply,he,ite_self])

omit [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)] in
theorem Respects.centered (hg : Respects p g) (h : Packed.Filtered z w g)
    (hw : Centered p w) : Centered p z := by
  intro c t
  let A : Link.Map K D D := ⟨(g c).val,(g c).inv,(g c).val_inv,(g c).inv_val⟩
  obtain ⟨e,he⟩ := A.matching
  have eq (i : D) : w c (e i) = z c i := by
    by_contra hn
    have ht := sum_lt_sum (fun j _ => (h c).1 _ _ (he j))
      ⟨i,mem_univ i,((h c).1 _ _ (he i)).lt_of_ne hn⟩
    rw [e.sum_comp,Controlled.cost_eq (h c)] at ht
    exact lt_irrefl _ ht
  have hl (i : D) := (hg c).1 _ _ (he i)
  have h₀ := hw c t
  rw [sum_filter,← e.sum_comp] at h₀
  simpa only [sum_filter,hl,eq] using h₀

theorem act_mul (g h : Group K C D) (f : Input K D I) :
    Many.Local.act pin (g*h) f = Many.Local.act pin g (Many.Local.act pin h f) := by
  funext v
  have eq : atVertex pin (g*h) v = atVertex pin g v * atVertex pin h v := by
    funext i
    apply Units.ext
    cases he : dual pin v i
    · simp [atVertex,he]
    simp [atVertex,he,Triangular.flip]
  rw [← at_action,eq,Local.action_plain,at_action,at_action]

theorem safe_change (h : Packed.Filtered z w g) (hs : Safe pin f z) :
    Safe pin (Many.Local.act pin g f) w := by
  intro v x hx
  obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero hx
  refine le_trans (sum_le_sum (fun i _ => ?_)) (hs v y (right_ne_zero_of_mul hy))
  apply (h (edge pin v i)).entry (a := dual pin v i)
  exact fun e => hy (mul_eq_zero_of_left (prod_eq_zero (mem_univ i) e) _)

theorem fixed_change (h : Packed.Filtered z w g) (hs : Fixed pin f z) :
    Fixed pin (Many.Local.act pin h.core f) w := by
  intro v x hx
  obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero hx
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (hs v y (right_ne_zero_of_mul hy))
  have e : Fiber.entry (h (edge pin v i)).core (dual pin v i) (x i) (y i) ≠ 0 :=
    fun hn => hy (mul_eq_zero_of_left (prod_eq_zero (mem_univ i) hn) _)
  rw [Triangular.Iso.entry_core] at e
  exact of_not_not fun hn => e (ite_eq_right hn)

theorem safe_back (h : Packed.Filtered z w (g*q⁻¹)) (hs : Safe pin (Many.Local.act pin g f) w) :
    Safe pin (Many.Local.act pin q f) z := by
  have he := safe_change pin h.inv hs
  rwa [← act_mul,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one] at he

theorem corrected {a : Group K C D}
    (hg : Respects p g) (hq : Respects p q) (h : Packed.Filtered z w (g*q⁻¹))
    (ha : Respects p a) (hb : Packed.Filtered z z a)
    (hf : Fixed pin (Many.Local.act pin (a*q) f) z) :
    ∃ b, Respects p b ∧ Packed.Filtered w w b ∧
      Fixed pin (Many.Local.act pin b (Many.Local.act pin g f)) w := by
  have hr := hg.mul p (hq.inv p)
  refine ⟨h.core * a * (g*q⁻¹)⁻¹,
    ((hr.core p h).mul p ha).mul p (hr.inv p),(h.core_iso.mul hb).mul h.inv,?_⟩
  rw [← act_mul,mul_inv_rev,inv_inv,mul_assoc _ (q * g⁻¹),mul_assoc q,
    inv_mul_cancel,mul_one,mul_assoc,act_mul]
  exact fixed_change pin h hf


end Physical

end Holant.Channel.Filtration