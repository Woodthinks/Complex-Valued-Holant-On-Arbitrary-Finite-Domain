import Holant.PassageReindex
import Holant.PassagePorts
import Holant.PassageOperators

/-! The physical inclusion followed by the incidence frame realizes
the wire simultaneously on density operators and signals. -/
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

open Passage Channel.Passage
variable {pin} (he : ∀ p, N.e p = Equiv.refl D) (h : Aligned N.sides pin)

include he h in
theorem port_frame (p : Σ v,I v) :
    ∃ (b : Bool) (U : Matrix (N.Kept p) (fibre (N := N) pin (pin p).1) ℂ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      Placement.Order ((r.wire pin (pin p).1).place b) (N.position p) (Equiv.refl D) ∧
      (r.wire pin (pin p).1).frame b = N.inclusion p * U ∧
      marginal I N.Kept (N.rescaled r.c) p = Channel.expand U (r.wire pin (pin p).1).rho ∧
      ∀ x, r.op pin p x = Channel.expand U ((r.wire pin (pin p).1).signal x) := by
  obtain ⟨b,e,hp,hf,ha,hu⟩ := r.read_port he h p
  refine ⟨b,columns (r.Q p) e,columns_left _ _,columns_right _ _,hp,?_,?_,?_⟩
  · ext d i
    rw [columns_mul]
    exact (hu d i).symm
  · exact (r.frames.freq p).symm.trans (columns_expand _ _ _ _ hf).symm
  intro x
  exact (columns_expand (r.Q p) e
    (fun i => x.val (r.a (pin.symm ((pin p).1,false)) i))
    (r.coord pin p x) (fun i => congrArg x.val (ha i))).symm

end Toral
end Holant.Pauli.Sites
