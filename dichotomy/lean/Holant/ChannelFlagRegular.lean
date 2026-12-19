import Holant.ChannelFlagMass
import Holant.ChannelFlagCoverReturn
import Holant.RegularCover

/-!
# Closedness on the original graph from a separating grading upstairs

The same distribution at each lift of a vertex again satisfies the
flow constraint. Thus the only splitting test on the cover is the
one for centered weights inside the weight spaces.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Regular

open Module Finset Physical
open scoped Classical

variable {K D C W : Type} {I : W → Type} [Field K] [Fintype D] [DecidableEq D]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  (pin : (Σ v, I v) ≃ C × Bool) (p : C → D → D)


variable [Fintype W] [Fintype C]

variable {Γ : Type} [Group Γ] [Fintype Γ] (σ : C × Bool → Γ)

omit [Fintype D] [DecidableEq D] [∀ v, DecidableEq (I v)] [Fintype W] [Fintype C] in
theorem degree_pages (z : Γ × C → D → ℝ) (v : W) (r : I v → D) :
    ∑ γ : Γ, degree (pinUp pin σ) z (γ,v) r =
    degree pin (fun c d => ∑ γ : Γ, z (γ,c) d) v r := by
  change (∑ γ : Γ, ∑ i : I v, signed (dual pin v i) (z (σ (pin ⟨v,i⟩) * γ,edge pin v i) (r i))) = _
  unfold degree
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  let a := pin ⟨v,i⟩
  change (∑ γ, signed a.2 (z (σ a * γ,a.1) (r i))) =
    signed a.2 (∑ γ, z (γ,a.1) (r i))
  change (∑ γ, (fun δ => signed a.2 (z (δ,a.1) (r i))) (Equiv.mulLeft (σ a) γ)) = _
  rw [Equiv.sum_comp (Equiv.mulLeft (σ a)) (fun γ => signed a.2 (z (γ,a.1) (r i)))]
  cases a.2 <;> simp [signed]

def labels (Γ : Type) (a : Γ × C) : D → D := p a.2

omit [DecidableEq D] [Fintype C] in
def massUp {f : Input K D I} (μ : MatchedFlow pin p f) :
    MatchedFlow (pinUp pin σ) (labels p Γ) (copies Γ f) where
  mass q t := μ.mass q.2 t
  nonneg q := μ.nonneg q.2
  positive q := μ.positive q.2
  total q := μ.total q.2
  balance z := by
    rw [Fintype.sum_prod_type,sum_comm]
    refine Eq.trans (sum_congr rfl fun v _ => ?_)
      (μ.balance (fun c d => ∑ γ : Γ, z (γ,c) d))
    change (∑ γ : Γ, ∑ t : I v → D, μ.mass v t * degree (pinUp pin σ) z (γ,v) t) = _
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    change ∑ γ : Γ, μ.mass v t * degree (pinUp pin σ) z (γ,v) t = _
    rw [← mul_sum,degree_pages]

theorem closed [DecidableEq C] [DecidableEq Γ] {q : ℕ} [CharP K q]
    (hq : (Fintype.card Γ).Coprime q) {f : Input K D I} (μ : MatchedFlow pin p f)
    (hg : Graded (pinUp pin σ) (labels p Γ) (copies Γ f))
    (hm : Semistable (pinUp pin σ) (labels p Γ) (copies Γ f))
    (ht : TraceSplits (pinUp pin σ) (labels p Γ) (copies Γ f)) :
    Packed.Closed (Physical.pack pin f) := by
  apply Packed.Cover.from_grading σ hq pin (pinUp pin σ)
    (labels := labels p Γ) (fun _ _ _ => rfl)
  · exact pack_graded _ _ hg
  · exact (massUp pin p σ μ).blocks _ _ hm ht


end Regular

end Holant.Channel.Filtration