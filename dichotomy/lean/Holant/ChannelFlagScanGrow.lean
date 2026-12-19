import Holant.ChannelFlagScanSpectator

/-!
# Uniform spectral control through one matched merge

The new scalar alphabet depends only on the old alphabet and a
dimension bound. The same alphabet controls both the joint spectrum
and the trace contraction constants used to recover the center.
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

def grow (n : ℕ) (L : Set ℂ) :=
  L ∪ Set.image2 (· * ·) (sums n L) (spectator n L) ∪
    sums n ((fun z : ℂ => z ^ 2) '' spectator n L)

theorem grow_finite (h : L.Finite) (n : ℕ) : (grow n L).Finite :=
  (h.union (Set.Finite.image2 _ (sums_finite h n) (spectator_finite h n))).union
    (sums_finite ((spectator_finite h n).image _) n)

theorem subset_grow (L : Set ℂ) (n : ℕ) : L ⊆ grow n L :=
  fun _ z => Or.inl (Or.inl z)

variable (M : Blocks X Y)

omit [DecidableEq X] [DecidableEq Y] in
theorem mass_ne (i : Fin M.n) : Replay.mass M i ≠ 0 := by
  let _ := amplitude_nonempty (M.theta i)
  have h : 0 < ∑ j, ((M.theta i).val j ^ 2)^2 :=
    sum_pos (fun j _ => pow_pos (pow_pos ((M.theta i).positive j) _) _) univ_nonempty
  simpa only [Replay.mass,Amplitudes.mass,Amplitudes.coeff,Complex.ofReal_sum,
    Complex.ofReal_pow] using Complex.ofReal_ne_zero.mpr h.ne'

variable {M}

theorem merge (hx : Fintype.card X ≤ n) (hy : Fintype.card Y ≤ n)
    (hl : In L (Channel.left M.rho)) (hr : In L (Channel.right M.rho)) :
    In (grow n L) M.rho ∧ ∀ i, Replay.mass M i ∈ grow n L := by
  constructor
  · rw [joint_rho M]
    apply in_frame
    rintro ⟨i,b,c⟩
    exact Or.inl (Or.inr (Set.mem_image2_of_mem
      (left_sums M hl hx i b) (spectator_mem M hr hx hy i c)))
  intro i
  right
  exact sum_mem (fun c => Set.mem_image_of_mem _ (spectator_mem M hr hx hy i c))
    ((c_bound M i).trans hy)

theorem matched_cut {G : ℂ → Prop} (hg : Good G (grow n L))
    (hx : Fintype.card X ≤ n) (hy : Fintype.card Y ≤ n)
    (hl : In L (Channel.left M.rho)) (hr : In L (Channel.right M.rho)) :
    Replay.cut G M :=
  ⟨(hl.mono (subset_grow _ n)).regular hg,fun i =>
    hg _ ((merge (M := M) hx hy hl hr).2 i) (mass_ne M i)⟩

end Spectra
end Holant.Channel.Filtration