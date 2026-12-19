import Holant.ChannelFlagScanSpectrum
import Holant.ClassicalRanks

/-!
# Finite alphabets for spectra

The nonzero spectrum of a partial frame is the range of its nonzero
diagonal coefficients. A bound on the dimension also bounds every
sum of eigenvalues with multiplicity that enters a marginal.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Spectra

open Matrix Finset Holant.Pauli
open scoped Classical ComplexOrder MatrixOrder Kronecker

variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [DecidableEq X] [DecidableEq Y] [DecidableEq I] [DecidableEq J]
    {L H : Set ℂ} {n : ℕ}

def In (L : Set ℂ) (A : Channel.Op X) : Prop :=
  ∀ z ∈ spectrum ℂ A, z ≠ 0 → z ∈ L

def Good (G : ℂ → Prop) (L : Set ℂ) := ∀ z ∈ L, z ≠ 0 → G z

theorem In.mono {A : Channel.Op X} (h : In L A) (h' : L ⊆ H) : In H A :=
  fun z hz hn => h' (h z hz hn)

theorem In.regular {G : ℂ → Prop} {A : Channel.Op X} (h : In L A) (hg : Good G L) :
    Replay.regular G A := fun z hz hn => hg z (h z hz hn) hn

omit [DecidableEq I] in
theorem spectrum_sum (M : Channel.Op X) (P : I → Channel.Op X) (w : I → ℂ)
    (h : ∑ i, P i = M) (he : ∀ i, M * P i = w i • P i)
    {z : ℂ} (hz : z ∈ spectrum ℂ M) (hn : z ≠ 0) : ∃ i, w i = z := by
  by_contra! h'
  let A := algebraMap ℂ (Channel.Op X) z - M
  let B := ∑ i, (z-w i)⁻¹ • P i
  have eq : A*B = M := by
    unfold B
    rw [Matrix.mul_sum,← h]
    refine sum_congr rfl fun i _ => ?_
    have u : A * P i = (z-w i) • P i := by
      unfold A
      rw [sub_mul,he,Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,
        Matrix.one_mul,sub_smul]
    rw [Matrix.mul_smul,u,inv_smul_smul₀ (sub_ne_zero.mpr (h' i).symm)]
  have e : A * (1 + B) = algebraMap ℂ (Channel.Op X) z := by
    rw [mul_add,mul_one,eq]
    exact sub_add_cancel _ _
  rw [spectrum.mem_iff] at hz
  exact hz (isUnit_of_mul_isUnit_left (show IsUnit (A * (1+B)) from
    e.symm ▸ (isUnit_iff_ne_zero.mpr hn).map _))

theorem in_frame (F : Channel.Frame X I) (w : I → ℂ)
    (h : ∀ i, w i ∈ L) : In L (F.diagonal w) := by
  intro z hz hn
  have hp (i : I) : F.diagonal w * (w i • F.unit i i) = w i • (w i • F.unit i i) := by
    rw [Matrix.mul_smul,F.diagonal_mul]
  obtain ⟨i,rfl⟩ := spectrum_sum _ _ _ rfl hp hz hn
  exact h i

theorem as_entries (F : Channel.Frame X I) {w : I → ℂ} (h : In L (F.diagonal w))
    (hn : ∀ i, w i ≠ 0) : ∀ i, w i ∈ L :=
  fun i => h _ (ReplayOp.frame_spectrum F _ i) (hn i)

omit [DecidableEq X] in
theorem frame_bound (F : Channel.Frame X I) : Fintype.card I ≤ Fintype.card X := by
  rw [← MatchedSpace.frame_rank F (fun _ => 1) (fun _ => one_ne_zero)]
  exact Matrix.rank_le_card_width _

def sums (n : ℕ) (L : Set ℂ) : Set ℂ :=
  ⋃ k ∈ Set.Iic n, Set.range fun u : Fin k → L => ∑ i, (u i).val

theorem sums_finite (h : L.Finite) (n : ℕ) : (sums n L).Finite := by
  let _ := h.fintype
  exact (Set.finite_Iic n).biUnion fun _ _ => Set.finite_range _

omit [DecidableEq I] in
theorem sum_mem {u : I → ℂ} (h : ∀ i, u i ∈ L) (hc : Fintype.card I ≤ n) :
    ∑ i, u i ∈ sums n L := by
  let e := (Fintype.equivFin I).symm
  exact Set.mem_iUnion.mpr ⟨Fintype.card I, Set.mem_iUnion.mpr
    ⟨hc, ⟨fun i => ⟨u (e i),h _⟩,e.sum_comp u⟩⟩⟩

end Spectra
end Holant.Channel.Filtration