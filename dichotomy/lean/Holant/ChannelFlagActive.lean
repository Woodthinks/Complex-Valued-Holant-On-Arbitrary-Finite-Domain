import Holant.ChannelFlagSlack

/-!
# Closed convex tests on a single apartment

The existence of a linear correction is a union over finitely many
possible supports of the residual. Each support imposes closed linear
inequalities on the weights. A joint correction proves convexity.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Packed

open Module Finset
open scoped Classical

variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

open Physical (Group)

namespace Powers


variable {n : ℕ} {S : Set (Tensor K C D)} {f : Tensor K C D} {r : ℝ}
    {w u v : C → D → ℝ}

structure Active (n : ℕ) (S : Set (Tensor K C D)) (f : Tensor K C D)
    (w : C → D → ℝ) (r : ℝ) : Prop where
  safe : Safe f w
  slack : Slack n S f w r

theorem Active.act_le (h : Active n S f u r) {g : Group K C D} (hg : Filtered u v g) :
    Active n S (act g f) v r :=
  ⟨hg.safe h.safe,h.slack.act_le hg⟩

theorem Active.mix [Infinite K] (h₁ : Active n S f u r) (h₂ : Active n S f v r) {t : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ 1) (he : ∀ c i, w c i = (1-t)*u c i + t*v c i) :
    Active n S f w r := by
  refine ⟨fun a ha => ?_,h₁.slack.mix h₂.slack ht hu he⟩
  have e : weight w a = (1-t) * weight u a + t * weight v a := by
    simp only [weight,he,signed_mix,mul_sum,sum_add_distrib]
  rw [e]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) (h₁.safe _ ha))
    (mul_nonpos_of_nonneg_of_nonpos ht (h₂.safe _ ha))

abbrev Supports (n : ℕ) (S : Set (Tensor K C D)) (f : Tensor K C D) :=
  {A : Finset (Term C D n) // ∃ z ∈ space n S, ∀ a, (tensor n f - z) a ≠ 0 → a ∈ A}

theorem active_closed (n : ℕ) (S : Set (Tensor K C D)) (f : Tensor K C D) (r : ℝ) :
    IsClosed {w | Active n S f w r} := by
  have hw (a : Word C D) : Continuous (fun w : C → D → ℝ => weight w a) := by
    refine continuous_finsetSum _ fun i _ => ?_
    have he : Continuous (fun w : C → D → ℝ => w i.1 (a i)) := (continuous_apply _).comp (continuous_apply _)
    cases h : i.2
    · exact he
    · exact he.neg
  have hs (a : Term C D n) : Continuous (fun w : C → D → ℝ => score w a) :=
    continuous_finsetSum _ fun _ _ => hw _
  have he : {w | Active n S f w r} =
      {w | ∀ a : {a // f a ≠ 0}, weight w a.val ≤ 0} ∩
      ⋃ A : Supports n S f, {w | ∀ a : A.val, score w a.val ≤ r} := by
    ext w
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iUnion]
    constructor
    · rintro ⟨h,⟨z,hz,hl⟩⟩
      let A := univ.filter fun a => (tensor n f - z) a ≠ 0
      exact ⟨fun a => h _ a.property,
        ⟨A,z,hz,fun a ha => mem_filter.mpr ⟨mem_univ _,ha⟩⟩,
        fun a => hl a.val (mem_filter.mp a.property).2⟩
    · rintro ⟨h,A,ha⟩
      obtain ⟨z,hz,hA⟩ := A.property
      exact ⟨fun a e => h ⟨a,e⟩,z,hz,fun a e => ha ⟨a,hA _ e⟩⟩
  rw [he]
  exact (closed_all fun _ => isClosed_le (hw _) continuous_const).inter
    (isClosed_iUnion_of_finite fun _ => closed_all fun _ => isClosed_le (hs _) continuous_const)


end Powers

end Packed

end Holant.Channel.Filtration