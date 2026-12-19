import Holant.ClassicalReadout

/-!
# The unweighted swap of a shared factor

The orthogonal projection onto the fixed algebra gives a weighted
swap. Its singular polar factor swaps the shared coordinates inside
every label while leaving both spectator coordinates in place.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Channel.Corners Interpolation
open scoped MatrixOrder ComplexOrder Kronecker

namespace Center

variable {X Y K : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype K]
  {L : Labels} {A : SA X} {D : Op X} (C : Chart A D L)

theorem sector_swap (i : L.Index) : C.pair i * C.swap i = C.swap i := by
  have hu (a d : L.Row i) : C.central i * C.unit i a d = C.unit i a d := by
    conv_lhs => rhs; rw [← (C.unit_leg i a d).left]
    rw [← Matrix.mul_assoc,C.central_left,(C.unit_leg i a d).left]
  simp only [Chart.pair,Chart.swap,Matrix.mul_sum,← Matrix.mul_kronecker_mul,hu]

theorem weighted_swap (w : L.Index → ℂ) :
    C.matchedPairs w * (∑ i, C.swap i) = ∑ i, w i • C.swap i := by
  rw [Chart.matchedPairs,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Matrix.smul_mul,sector_swap]
  intro j _ hj
  rw [Matrix.smul_mul,← C.swap_square,Matrix.mul_assoc,C.swap_cross (Ne.symm hj),
    Matrix.mul_zero,smul_zero]

theorem rotated_root :
    root (shuffle C.orthogonal * shuffle C.orthogonal) =
      C.matchedPairs (fun i => (C.multiplicity i)⁻¹) := by
  have hp : (C.matchedPairs (fun i => (C.multiplicity i)⁻¹)).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ => (C.pair_pos i).smul (inv_nonneg.mpr (C.multiplicity_pos i).le)
  apply (CFC.sqrt_eq_iff _ _ C.rotated_square_pos.nonneg hp.nonneg).mpr
  rw [C.matchedPairs_mul,C.rotated_square]
  simp only [Pi.mul_def,sq]

theorem polar :
    powerAt C.rotated_square_pos (-(1/2)) * shuffle C.orthogonal = ∑ i, C.swap i := by
  have he : root (shuffle C.orthogonal * shuffle C.orthogonal) * (∑ i, C.swap i) =
      shuffle C.orthogonal := by rw [rotated_root,weighted_swap,C.rotate_orthogonal]
  have hh := (powerAt_support C.rotated_square_pos).unique C.rotated_square_pos
    C.equalLabels_support
  calc
    _ = powerAt C.rotated_square_pos (-(1/2)) *
        (root (shuffle C.orthogonal * shuffle C.orthogonal) * (∑ i, C.swap i)) := by rw [he]
    _ = _ := by
      rw [← Matrix.mul_assoc,← powerAt_root C.rotated_square_pos,powerAt_mul,neg_add_cancel,
        hh,C.equalLabels_eq,weighted_swap]
      simp

variable {ι : Type} {β : ι → Type} {Γ : Mixing.TypedReturns β}
  {a u : Mixing.Tag β X} {V : K → Matrix X Y ℂ} {h : Supported V}

set_option maxHeartbeats 800000 in
theorem exchange (d : Register.Loop Γ a u V) (F : Chart (fixed h) (sigma V) L) :
    (∑ i, F.swap i) ∈ Γ.gates (a.pair a) := by
  have he : matrixAt pack (expectation h) ∈ Γ.gates (a.pair u) :=
    Mixing.TypedReturns.Closed.hull_powers d.closed d.channel (expectation_hull h)
  have ho : F.orthogonal ∈ Γ.gates (a.pair u) :=
    Mixing.TypedReturns.Closed.hull_powers d.closed
      (Γ.mul _ he _ (Γ.adj _ he)) F.orthogonal_hull
  have ht := d.turn _ ho
  rw [← polar F]
  have hf : powerAt F.rotated_square_pos (-(1/2)) ∈ Γ.gates (a.pair a) :=
    Mixing.TypedReturns.Closed.hull_powers d.closed (Γ.mul _ ht _ ht)
      (powerAt_hull F.rotated_square_pos (-(1/2)))
  exact Γ.mul _ hf _ ht

end Center

end Holant.Pauli

