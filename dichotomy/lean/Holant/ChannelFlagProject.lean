import Holant.ChannelFlagCharacter
import Holant.ChannelFlagMask

/-!
# Projecting a tensor word onto weight classes

Invariant spans are closed under projections defined by any real
weight condition. On an admissible tensor the zero-weight projection
is precisely the tensor word of the initial form.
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


open Extension

variable {n : ℕ} {S : Set (Tensor K C D)}

theorem project [Infinite K] (p : ℝ → Prop) (w : C → D → ℝ)
    {u : Layer K C D n} (hu : u ∈ space n S) :
    mask (fun a => p (score w a)) u ∈ space n S := by
  let d := fun (t : C × D × Kˣ) (a : Term C D n) => ((t.2.2 ^ (tally t.1 t.2.1 a) : Kˣ) : K)
  refine mask_mem (space n S) d ?_ _ ?_ hu
  · rintro ⟨c,i,z⟩ v hv
    convert invariant (scale c i z) hv using 1
    exact funext fun a => (move_scale c i z v a).symm
  · intro a b h ha
    have eq (c : C) (i : D) : tally c i a = tally c i b :=
      different_powers (K := K) fun z => Units.ext (h (c,i,z))
    have e : score w a = score w b := by simp only [score_tally,eq]
    exact e ▸ ha

variable {f h : Tensor K C D} {w : C → D → ℝ}

omit [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem nonpos (hf : Safe f w) (a : Term C D n) (h : tensor n f a ≠ 0) :
    score w a ≤ 0 := by
  exact sum_nonpos fun i _ => hf _ (fun e => h (prod_eq_zero (mem_univ i) e))

omit [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem tensor_grade (hf : Safe f w) (n : ℕ) :
    tensor n (grade f w) = mask (fun a => score w a = 0) (tensor n f) := by
  funext a
  by_cases he : ∀ i, weight w (a.2 i) = 0
  · have hz : score w a = 0 := sum_eq_zero fun i _ => he i
    simp [tensor,mask,hz,grade,he]
  push Not at he
  obtain ⟨j,hj⟩ := he
  have h₁ : tensor n (grade f w) a = 0 :=
    prod_eq_zero (mem_univ j) (ite_eq_right hj)
  rw [h₁,mask]
  split
  · rename_i hs
    by_contra hn
    have hl (i : Fin a.1.val) : weight w (a.2 i) ≤ 0 :=
      hf _ fun e => (Ne.symm hn) (prod_eq_zero (mem_univ i) e)
    have h₂ := sum_lt_sum (s := univ) (fun i _ => hl i) ⟨j,mem_univ _,(hl j).lt_of_ne hj⟩
    exact hs.not_lt (by simpa [score] using h₂)
  rfl

theorem step_mem [Infinite K] (e : Step f h) (n : ℕ) : tensor n h ∈ space n {f} := by
  obtain ⟨g,w,hg,rfl⟩ := e
  rw [tensor_grade hg,← move_tensor]
  have hm : tensor n f ∈ space n ({f} : Set (Tensor K C D)) :=
    mem (f := f) (S := {f}) (Set.mem_singleton _) n
  exact project (· = 0) w (invariant g hm)


end Powers

end Packed

end Holant.Channel.Filtration