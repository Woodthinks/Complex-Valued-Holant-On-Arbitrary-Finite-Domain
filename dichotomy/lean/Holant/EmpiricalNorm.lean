import Holant.EmpiricalPrepare

/-! Total mass and normalization including nullary tensors. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Pauli.Sites
open Matrix Channel Cook.Directed Conditional Change Assembly Gauge
open Holant.Pauli.Torus
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {A : Cook.Directed.Bundle C} {S : Set (Gate A D)}
  [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  [Nonempty D] (N : Sites S I (fun _ => D))

namespace Toral
open Holant.Cartan.Network
variable {N} (r : N.Toral) {J : Type} (pin : (Σ v,I v) ≃ J × Bool)

open Change.Torus Holant.Cartan Finset


open Channel.Filtration.Local

variable {v : V}

theorem empirical_total {w : Directions (r.localDirections v)} (hw : r.fitted w) :
    ∑ x : r.tuples v, mass (System.localQ r.Q v) (r.output w) x.val = 1 := by
  cases isEmpty_or_nonempty (I v) with
  | inl h =>
    refine Eq.trans ?_ (prob_total (System.localQ r.Q v) (N.rescaled r.c v) (r.L.spot v).norm)
    refine sum_congr rfl fun x _ => ?_
    simp [Change.Torus.prob,mass,r.output_read]
  | inr h =>
    obtain ⟨i⟩ := h
    have hc : (fun _ => (1 : ℝ)) ∈ r.directions ⟨v,i⟩ :=
      const_toral ((r.L.spot v).one_mem i) ((r.L.spot v).mul i) (r.Q ⟨v,i⟩) 1
    have he := hw i _ hc
    have := r.tuples_nonempty v
    have ht : (Fintype.card (r.tuples v) : ℝ) ≠ 0 := by positivity
    simpa only [mul_one,sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ ht] using he

theorem output_norm {w : Directions (r.localDirections v)} (hw : r.fitted w) :
    NormOne (r.output w) := by
  let Q := System.localQ r.Q v
  let g := N.rescaled r.c v
  let f := r.output w
  have hm : ∑ x, mass Q f x = 1 := by
    rw [← Fintype.sum_subtype_add_sum_subtype (p := fun x => turn Q g x ≠ 0) (f := mass Q f),
      r.empirical_total hw]
    apply add_eq_left.mpr
    refine sum_eq_zero fun x _ => ?_
    have he : turn Q f x.val = 0 := not_not.mp (fun h => x.property ((r.output_support w _).mp h))
    simp [mass,he]
  have hc := congrArg Complex.ofReal hm
  simp only [mass,Complex.ofReal_sum,Complex.ofReal_one,Complex.normSq_eq_conj_mul_self,
    ← Complex.star_def] at hc
  change star (turn Q f) ⬝ᵥ turn Q f = 1 at hc
  rw [turn_dot,dotProduct_comm] at hc
  exact hc

end Toral
end Holant.Pauli.Sites
