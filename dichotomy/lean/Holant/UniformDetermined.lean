import Holant.PassageRows
import Holant.ChannelFlagPhases

/-! The missing weight at any position is determined by the other
weights on every supported local tuple. -/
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

open Channel.Filtration
variable {pin} (h : Aligned N.sides pin)

theorem tuple_determined {v : V} (i : I v) (x y : r.tuples v)
    (he : ∀ j, j ≠ i → r.a ⟨v,j⟩ (x.val j) = r.a ⟨v,j⟩ (y.val j)) :
    r.a ⟨v,i⟩ (x.val i) = r.a ⟨v,i⟩ (y.val i) := by
  by_cases hj : ∃ j, j ≠ i
  · apply (r.names.names ⟨v,i⟩ _ _).mpr
    intro z hz
    obtain ⟨u,hu,hi,hs⟩ := (r.frames.1 v).stabilizes i hj z hz
    have hxy := (hs _ x.property).trans (hs _ y.property).symm
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => u j (y.val j))
      (mem_univ i),hi] at hxy
    have hr : (∑ j ∈ univ.erase i, u j (x.val j)) = ∑ j ∈ univ.erase i, u j (y.val j) :=
      sum_congr rfl fun j ht => (r.names.names ⟨v,j⟩ _ _).mp
        (he j (mem_erase.mp ht).1) _ (hu j)
    exact add_right_cancel (hxy.trans (congrArg (_ + ·) hr.symm))
  exact congrArg _ (((r.L.spot v).lonely i hj).elim _ _)

def labelsAt (pin : (Σ v,I v) ≃ J × Bool) (v : V) :=
  fun i => r.refined pin (pin ⟨v,i⟩).1

include h in
theorem determined (v : V) :
    Channel.Filtration.Local.Determined (r.labelsAt pin v) (r.evaluatedInput v) := by
  intro i x y hx hy he
  obtain ⟨x,rfl⟩ := r.evaluated_ne v x hx
  obtain ⟨y,rfl⟩ := r.evaluated_ne v y hy
  have ht (j : I v) (z : r.tuples v) :
      r.labelsAt pin v j (N.codeWord v z.val j) = r.a ⟨v,j⟩ (z.val j) :=
    r.refined_code h _ _
  rw [ht i x,ht i y]
  exact r.tuple_determined i x y fun j hj =>
    (ht j x).symm.trans ((he j hj).trans (ht j y))

end Toral
end Holant.Pauli.Sites
