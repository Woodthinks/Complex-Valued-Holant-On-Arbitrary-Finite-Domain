import Holant.TorusRefined
import Holant.ChannelFlagPadding
import Holant.DescentCover

/-! Padding from the occupied spaces to the original alphabet.
The mask for the complement is separately fixed by the input. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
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

open Channel.Filtration.Regular
open Channel.Filtration.Physical (Fixed edge Input)

abbrev evaluatedInput : Input ℂ D I :=
  N.pad fun v => turn (System.localQ r.Q v) (N.rescaled r.c v)

theorem evaluated_ne (v : V) (x : I v → D) (hx : r.evaluatedInput v x ≠ 0) :
    ∃ y : r.tuples v, N.codeWord v y.val = x := by
  obtain ⟨y,hy,he⟩ := N.pad_ne _ hx
  exact ⟨⟨y,he⟩,hy⟩

theorem supported (v : V) (x : r.tuples v) : r.evaluatedInput v (N.codeWord v x.val) ≠ 0 := by
  rw [evaluatedInput,N.pad_apply]
  exact x.property

theorem contained (c : V → ℂ) (v : V) (x : I v → D)
    (hx : N.pad (fun u => c u • N.read r.Q u) v x ≠ 0) : r.evaluatedInput v x ≠ 0 := by
  obtain ⟨y,rfl,hy⟩ := N.pad_ne _ hx
  rw [evaluatedInput,N.pad_apply,rescaled,map_smul,Pi.smul_apply,smul_eq_mul]
  exact mul_ne_zero (r.hc v) (right_ne_zero_of_mul hy)

def mask (c : J) (d : D) : ℝ := if d ∈ active (N := N) pin c then 0 else 1

theorem mask_splits : Channel.Filtration.Physical.Refines (r.name pin) (r.refined pin) (mask (N := N) pin) := by
  intro c d e
  rw [r.refined_eq]
  by_cases hd : d ∈ active (N := N) pin c <;> by_cases he : e ∈ active (N := N) pin c
  · simp [mask,hd,he]
  · simp [mask,hd,he]
  · simp [mask,hd,he]
  have ht : r.name pin c d = r.name pin c e := by
    dsimp only [name]
    rw [Function.invFun_neg hd,Function.invFun_neg he]
  simp [mask,hd,he,ht]

variable {pin} (h : Aligned N.sides pin)
include h in
theorem mask_fixed : Fixed pin r.evaluatedInput (mask (N := N) pin) := by
  intro v x hx
  obtain ⟨y,rfl⟩ := r.evaluated_ne v x hx
  apply sum_eq_zero
  intro i _
  have hs : mask (N := N) pin (pin ⟨v,i⟩).1 (N.codeWord v y.val i) = 0 := by
    rw [mask,active_port h,ite_eq_left]
    exact ⟨_,rfl⟩
  change Channel.Filtration.signed _ (mask (N := N) pin (pin ⟨v,i⟩).1 (N.codeWord v y.val i)) = _
  rw [hs]
  simp [Channel.Filtration.signed]

end Toral
end Holant.Pauli.Sites
