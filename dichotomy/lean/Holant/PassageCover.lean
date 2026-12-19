import Holant.PassageCrossing
import Holant.PassageRows
import Holant.TransportWeights

/-! A regular grading cover of uniformly bounded degree for any physical
network, including singular wires and all dangling complement coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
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

open Passage Channel.Passage
attribute [local instance high] modeNorm modeSemi modeSpace
variable {pin} (he : ∀ p, N.e p = Equiv.refl D) (h : Aligned N.sides pin)
    {v : V} {i j : I v}

open Channel.Filtration.Regular
open Channel.Filtration.Physical (Fixed edge Input)
open scoped RealInnerProductSpace

include h in
theorem coordinated (hij : i ≠ j) :
    Channel.Filtration.Regular.Match (E := fun c => ↥(r.mode pin c)) pin r.evaluatedInput
      (r.probe pin) v j i (r.transfer h hij) := by
  intro x y
  obtain ⟨z,hz⟩ := r.evaluated_ne v x.val x.property
  rw [← hz]
  change ⟪r.probe pin (pin ⟨v,j⟩).1 (N.code ⟨v,j⟩ (z.val j)),_⟫ =
    ⟪r.probe pin (pin ⟨v,i⟩).1 (N.code ⟨v,i⟩ (z.val i)),_⟫
  erw [r.transfer_reverse h hij,r.probe_code h ⟨v,j⟩,r.probe_code h ⟨v,i⟩]
  exact r.agree h hij.symm y z

variable [DecidableEq D] (H : Physical S)
include he h in
theorem transports :
    Transports (E := fun c => ↥(r.mode pin c)) pin (r.name pin) r.evaluatedInput
      (Passage.system (X := fibre (N := N) pin) H (r.wire pin)) (r.probe pin) where
  labels := r.probe_eq pin
  total := r.probe_total pin
  attained v j d := by
    obtain ⟨x,hx⟩ := r.name_live h ⟨v,j⟩ d
    obtain ⟨y,hy⟩ := r.attained v j x
    refine ⟨⟨_,r.supported v y⟩,(r.probe_eq _ _ _ _).mpr ?_⟩
    change r.name pin (pin ⟨v,j⟩).1 d =
      r.name pin (pin ⟨v,j⟩).1 (N.code ⟨v,j⟩ (y.val j))
    rw [r.name_code h,hy,hx]
  shared v j x hx := by
    obtain ⟨i,hij,hu⟩ := r.visible h j x hx
    exact ⟨i,r.transfer h hij,hij,r.crossing he h hij,hu,r.coordinated h hij⟩

include H he h in
theorem cover [Fintype J] {k : ℕ} (hk : ∀ v, Fintype.card (I v) ≤ k) (c : V → ℂ) :
    Covered pin (r.refined pin) (N.pad (fun v => c v • N.read r.Q v))
      (max 2 k * (Fintype.card D * Fintype.card D)).factorial := by
  have h0 : Covered pin (r.name pin) r.evaluatedInput
      (max 2 k * (Fintype.card D * Fintype.card D)).factorial :=
    (r.transports he h H).cover hk (r.finrank pin)
  exact (h0.refine _ (r.mask_fixed h) (r.mask_splits pin)).restrict (r.contained c)

end Toral
end Holant.Pauli.Sites
