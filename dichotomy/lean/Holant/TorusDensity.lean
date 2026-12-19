import Holant.TorusStabilizer
import Holant.TorusBlocks

/-! Every available faithful marginal supported in the original weight
pattern has its logarithm in the same toral subspace. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Gauge Mixing Matrix Finset Bundle
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {K : I → Type} [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
    {R : ∀ i, Set (Op (K i))} {g : Config K → ℂ}


namespace Choice.Frames
open Holant.Pauli.Change.Torus
variable {L : Choice R g} {Q : ∀ i, Rot (K i)} (H : L.Frames Q)
include H

theorem determined_on (i : I) (z : K i → ℝ) (hz : z ∈ toral (R i) (Q i))
    (x x' : Config K) (hx : turn Q g x ≠ 0) (hx' : turn Q g x' ≠ 0)
    (he : ∀ j, j ≠ i → x j = x' j) : z (x i) = z (x' i) := by
  by_cases hj : ∃ j, j ≠ i
  · exact H.determined i hj z hz x x' hx hx' he
  exact congrArg z ((L.site.lonely i hj).elim _ _)

theorem log_density (i : I) (f : Config K → ℂ)
    (hs : ∀ x, turn Q f x ≠ 0 → turn Q g x ≠ 0)
    (hp : (reduced f (one K i)).PosDef) (hr : reduced f (one K i) ∈ R i) :
    ∃ z ∈ toral (R i) (Q i), realRotate (Q i) (Real.exp ∘ z) = reduced f (one K i) := by
  have ht := log_tangent_of_pos hp (L.site.one_mem i) (L.site.mul i) hr
  have hm : supportedLog (reduced f (one K i)) ∈ L.torus i := by
    apply L.maximal i ht (log_hermitian hp.isHermitian)
    intro M hM
    obtain ⟨z,hz,rfl⟩ := (H i).expand hM
    apply log_commute hp.posSemidef
    exact (rotated_blocks Q f i z (fun x y hx hy =>
      H.determined_on i z hz x y (hs _ hx) (hs _ hy))).symm
  obtain ⟨z,hz,he⟩ := (H i).expand hm
  rw [log_real hp.isHermitian] at he
  refine ⟨z,hz,(functional_eq he Real.exp).trans ?_⟩
  rw [show Real.exp ∘ (Real.log ∘ hp.isHermitian.eigenvalues) = hp.isHermitian.eigenvalues by
    funext x; exact Real.exp_log (hp.eigenvalues_pos x)]
  exact hp.isHermitian.spectral_theorem.symm

end Choice.Frames
end Holant.Pauli.Change
