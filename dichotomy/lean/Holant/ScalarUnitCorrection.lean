import Holant.ScalarFlow
import Holant.ScalarUnwind
import Holant.ScalarBlock
import Holant.ChannelFlagOrderLinear

/-! Turn the additive valuation factorization on the base graph into
unit phases without changing the admissible toral direction spaces. -/

set_option autoImplicit false
noncomputable section

namespace Holant.PhaseFlow.Network
open Finset Channel Channel.Filtration.Local Pauli.Display

variable {V E k : Type} {L : E → Type} {A : V → Type} [Field k]
  [Fintype V] [Fintype E] [∀ v, Fintype (A v)] [∀ e, Fintype (L e)]
  {P : Network L A} {U : ∀ e, Submodule ℝ (L e → ℝ)}
  {v : Descent.Place k} {p : ℕ} [CharP k p]

omit [Fintype V] [∀ e, Fintype (L e)] in
theorem pull_ratLinear (P : Network L A) (T : ℝ →ₗ[ℚ] ℝ)
    (b : Bool) (z : ∀ e, L e → ℝ) (x : Cell A) :
    T (P.pull b z x) = P.pull b (fun e => T ∘ z e) x := by
  simp only [pull, map_sum, map_zsmul, Function.comp_apply]

omit [Fintype V] [∀ e, Fintype (L e)] in
theorem Factor.units_of_order (hp : p.Prime) (hv : v.Rational p) {lam : Cell A → ℂ}
    (hphase : ∀ x, star (lam x) * lam x = 1)
    (h : P.Factor U (fun x => Character.order v hp (lam x)))
    (hstable : ∀ e z, z ∈ U e → ∀ T : ℝ →ₗ[ℚ] ℝ, (T ∘ z) ∈ U e) :
    ∃ (z w : ∀ e, L e → ℝ) (c : V → ℝ), (∀ e, z e ∈ U e) ∧
      ∀ x, UnitPhase v
        (angleUnit (P.pull false z x + (c x.1 + (P.pull false w x - P.pull true w x))) * lam x) := by
  obtain ⟨T,hT⟩ := PhaseFlow.unwind v hp hv
  obtain ⟨z,w,c,hz,he⟩ := h
  refine ⟨fun e => T ∘ z e, fun e => T ∘ w e, T ∘ c,
    fun e => hstable e _ (hz e) T, fun x => ?_⟩
  have hx := congrArg T (he x)
  simp only [map_add, map_sub, pull_ratLinear] at hx
  exact hx ▸ hT (lam x) (hphase x)

end Holant.PhaseFlow.Network

namespace Holant.Pauli.Sites.Toral
open Channel Cook.Directed

variable {C D W : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)} [Fintype W]
  {I : W → Type} [∀ w, Fintype (I w)] [∀ w, DecidableEq (I w)]
  {N : Sites S I (fun _ => D)} (r : N.Toral)
  {q : Σ w, I w} (Wq : N.Profile q)

omit [DecidableEq D] in
theorem blockSpace_ratLinear {z : Wq.J → ℝ} (hz : z ∈ r.blockSpace Wq)
    (T : ℝ →ₗ[ℚ] ℝ) : (T ∘ z) ∈ r.blockSpace Wq := by
  obtain ⟨u,hu,hc⟩ := hz
  refine ⟨T ∘ u, ?_, fun j x y h => congrArg T (hc j x y h)⟩
  exact rational_tangent ((r.L.spot q.1).one_mem q.2) ((r.L.spot q.1).mul q.2) hu T

end Holant.Pauli.Sites.Toral
