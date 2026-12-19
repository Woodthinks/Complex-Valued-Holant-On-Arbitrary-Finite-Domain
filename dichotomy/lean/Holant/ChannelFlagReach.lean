import Holant.ChannelFlagApartment

/-!
# Accessing the convex test from weight limits

Any one-step limit in the prescribed family produces a feasible
point with a strictly negative threshold. In a closed orbit a test
in a ground-field frame forces membership of the original power.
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

variable {L : Type} [Field L]


variable {φ : L →+* K} {n : ℕ} {S : Set (Tensor K C D)}
    {f : Tensor K C D} {w : C → D → ℝ} {r : ℝ}

omit [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem weight_scale (w : C → D → ℝ) (a : ℝ) (x : Word C D) :
    weight (fun c i => a * w c i) x = a * weight w x := by
  unfold weight
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  cases i.2 <;> simp [signed]

theorem patch_nonempty {g : Group L C D} (hf : Safe (act (extend φ g) f) w)
    (hs : grade (act (extend φ g) f) w ∈ S) (n : ℕ) :
    ∃ r < 0, (patch φ n S f r).Nonempty := by
  obtain ⟨a,ha,hb⟩ := Physical.shrink w
  let u := fun c i => a * w c i
  have hn : Safe (act (extend φ g) f) u := by
    intro x hx
    rw [weight_scale]
    exact mul_nonpos_of_nonneg_of_nonpos ha.le (hf x hx)
  have e : grade (act (extend φ g) f) u = grade (act (extend φ g) f) w := by
    funext x
    simp [grade,u,weight_scale,ha.ne']
  have he' : grade (act (extend φ g) f) u ∈ S := by rwa [e]
  obtain ⟨r,hr,hl⟩ := Slack.start hn (mem he' n)
  choose b he using fun c => Fiber.transition_surj (Pi.basisFun L D) (g c)
  let x : Point L C D := fun c => frame (b c) (u c) (hb c)
  have eg : changeOf b = g := funext he
  have ex : reading x b = u := funext fun c => funext (frame_at (b c) (u c) (hb c))
  refine ⟨r,hr,x,b,fun c => frame_adapted _ _ _,?_⟩
  rw [eg,ex]
  exact ⟨hn,hl⟩

theorem contradicts [Infinite K] {t : Tensor L C D} (h : Closed t) (hr : r < 0)
    {g : Group L C D} (ha : Active n S (act (extend φ g) (lift φ t)) w r) :
    tensor n (lift φ t) ∈ space n S := by
  rw [act_lift] at ha
  obtain ⟨q,hq⟩ := h g w ((safe_lift _ _ _).mp ha.safe)
  have hv := ha.slack.zero hr ha.safe
  rw [grade_lift,← hq,← act_lift] at hv
  have hu := invariant (extend φ q)⁻¹ hv
  rwa [move_tensor,← act_mul,inv_mul_cancel,act_one] at hu


end Powers

end Packed

end Holant.Channel.Filtration