import Holant.UniformBlocks
import Holant.WeightFit

/-! Matching the empirical law on the support of a local tensor
by independent positive filters in its maximal torus. -/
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

theorem tuples_nonempty (v : V) : Nonempty (r.tuples v) := by
  by_contra! hn
  have he := prob_total (System.localQ r.Q v) (N.rescaled r.c v) (r.L.spot v).norm
  change ∑ x : r.tuples v, r.prob ⟨v,x⟩ = 1 at he
  simp at he

theorem coordinates [Nonempty (I v)] (u : r.tuples v → ℝ) (hu : u ∈ r.values v) :
    ∃ w : Directions (r.localDirections v), ∀ x : r.tuples v,
      (∑ i, (w i).val (r.a ⟨v,i⟩ (x.val i))) = u x := by
  obtain ⟨f,hf,rfl⟩ := Change.Torus.span (r.L.localChoice r.T v) u hu
  have hi (i : I v) : ∃ b ∈ r.directions ⟨v,i⟩, ∀ x : r.tuples v,
      b (r.a ⟨v,i⟩ (x.val i)) = f i x := by
    obtain ⟨z,hz,e⟩ := hf i
    obtain ⟨b,hb,he⟩ := (r.names.names ⟨v,i⟩).factor hz
    exact ⟨b,hb.1,fun x => by rw [e]; exact (he _).symm⟩
  choose b hb he using hi
  exact ⟨fun i => ⟨b i,hb i⟩,fun x => by simp only [he,Finset.sum_apply]⟩

def fitted (w : Directions (r.localDirections v)) : Prop :=
  ∀ i : I v, ∀ u ∈ r.directions ⟨v,i⟩, ∑ x : r.tuples v,
      mass (System.localQ r.Q v) (r.output w) x.val * u (r.a ⟨v,i⟩ (x.val i)) =
    ∑ x : r.tuples v, ((Fintype.card (r.tuples v) : ℝ)⁻¹) * u (r.a ⟨v,i⟩ (x.val i))

theorem fit (v : V) : ∃ w : Directions (r.localDirections v), r.fitted w := by
  cases isEmpty_or_nonempty (I v) with
  | inl h => exact ⟨0,fun i => isEmptyElim i⟩
  | inr h =>
    have := r.tuples_nonempty v
    let b := (Fintype.card (r.tuples v) : ℝ)⁻¹
    have hb : 0 < b := by unfold b; positivity
    obtain ⟨z,hz,hs⟩ := Weight.fit (r.values v) (p := Change.Torus.prob (System.localQ r.Q v) (N.rescaled r.c v)) (q := fun _ => b)
      positive (fun _ => hb)
    obtain ⟨w,hw⟩ := r.coordinates z hz
    refine ⟨w,fun i u hu => ?_⟩
    have ha := hs (fun x => u (r.a ⟨v,i⟩ (x.val i)))
      (atSlot_le i ⟨u ∘ r.a ⟨v,i⟩,hu,rfl⟩)
    simp only [sub_mul,sum_sub_distrib,sub_eq_zero] at ha
    refine Eq.trans ?_ ha
    apply sum_congr rfl
    intro x _
    have hm := filter_mass (System.localQ r.Q v) (N.rescaled r.c v) (r.angles w) 1 x.val
    rw [one_smul,map_one,one_mul] at hm
    unfold angles at hm
    simp only [Function.comp_apply,hw] at hm
    exact congrArg (· * u (r.a ⟨v,i⟩ (x.val i))) hm

end Toral
end Holant.Pauli.Sites
