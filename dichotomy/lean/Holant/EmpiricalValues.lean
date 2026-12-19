import Holant.EmpiricalTwist
import Holant.ChannelFlagKron

/-! The fitted ket in diagonal coordinates. Its scalar factor depends
only on the tuple of weight names. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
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

variable (w t : Directions (r.localDirections v))

def multiplier (y : I v → D) : ℂ :=
  (∏ i, angleUnit ((t i).val (y i))) *
    (Real.exp (1/2 * ∑ i, (w i).val (y i)) : ℂ)

theorem multiplier_ne (y : I v → D) : r.multiplier w t y ≠ 0 := by
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _) (by simp)

theorem read_phased (x : Config (Local I N.Kept v)) :
    turn (System.localQ r.Q v) (r.phased w t) x =
      r.multiplier w t (fun i => r.a ⟨v,i⟩ (x i)) *
        turn (System.localQ r.Q v) (N.rescaled r.c v) x := by
  let Q := System.localQ r.Q v
  let z := fun i => angleUnit ∘ r.angles t i
  let R := kron (fun i => (Q i).valᴴ)
  have he : R * kron (r.spins t) =
      Matrix.diagonal (fun x => ∏ i, z i (x i)) * R := by
    rw [← Channel.Filtration.Positive.kron_diagonal z]
    unfold R
    rw [kron_mul,kron_mul]
    congr 1
    funext i
    change (Q i).valᴴ * ((Q i).val * Matrix.diagonal (z i) * (Q i).valᴴ) = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,rot_left,Matrix.one_mul]
  change (R *ᵥ (kron (r.spins t) *ᵥ r.output w)) x = _
  rw [Matrix.mulVec_mulVec,he,← Matrix.mulVec_mulVec,Matrix.mulVec_diagonal]
  change _ * turn (System.localQ r.Q v) (r.output w) x = _
  rw [r.output_read,multiplier,mul_assoc]
  rfl

end Toral
end Holant.Pauli.Sites
