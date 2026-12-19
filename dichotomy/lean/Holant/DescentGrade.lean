import Holant.ChannelFlagDiamond
import Holant.ChannelFlagRegular

/-! Graded reductions with a positive balanced flow have no one-step limit at zero.
This requires no simultaneous splitting of the centered filtrations. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
open Finset
open scoped Classical
variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
namespace Packed
open Physical (Group)
variable {p : C → D → D} {f : Tensor K C D}

theorem graded_live (h : Graded p f)
    (hb : ∀ g : Group K C D, Physical.Respects p g → ∀ w,
      Safe (act g f) w → grade (act g f) w ≠ 0) : ¬ Step f 0 := by
  obtain ⟨z,hz,hf⟩ := h
  rintro ⟨g,w,hs,he⟩
  obtain ⟨v,l,r,e,hl,hr⟩ := reduce_pair z w g
  rw [e,act_mul] at hs he
  have h₀ := hl.safe_iff.mp hs
  rw [hl.initial h₀] at he
  have h₁ : grade (act r f) v = 0 := by
    by_contra hn
    exact act_ne _ hn he
  have hu := h₀.restrict z
  rw [hr.initial hf.safe,hf.grade_eq] at hu
  apply hb _ (hr.blocks hz) v hu
  rw [← hf.grade_eq,← hr.initial hf.safe,grade_comm,h₁]
  funext x
  simp [grade]

theorem copy_null {Γ : Type} [Fintype Γ] [DecidableEq Γ] [Nonempty Γ]
    (π : C × Bool → Equiv.Perm Γ) (h : Step f 0) : Step (Cover.copy π f) 0 := by
  obtain ⟨g,w,hs,he⟩ := h
  refine ⟨Cover.spread Γ g,Cover.raised w,?_,?_⟩
  · rw [Cover.copy_act]
    exact Cover.copy_safe π hs
  rw [Cover.copy_act]
  funext x
  by_cases hx : Cover.copy π (act g f) x = 0
  · simp [grade,hx]
  have hn : weight (Cover.raised w) x < 0 := by
    rw [Cover.weight_raised π]
    apply sum_neg (s := univ) _ univ_nonempty
    intro b _
    have ha : act g f (Cover.pages π x b) ≠ 0 :=
      fun h => hx (prod_eq_zero (mem_univ b) h)
    refine lt_of_le_of_ne (hs _ ha) fun hw => ha ?_
    simpa [grade,hw] using congrFun he (Cover.pages π x b)
  simp [grade,hn.ne]

end Packed
end Holant.Channel.Filtration
