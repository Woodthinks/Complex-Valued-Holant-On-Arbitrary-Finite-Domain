import Holant.ChannelFlagScanJoint

/-!
# Spectator eigenvalues as ratios of marginal sums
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

def spectator (n : ℕ) (L : Set ℂ) := Set.image2 (· / ·) (sums n L) (sums n (sums n L))

theorem spectator_finite (h : L.Finite) (n : ℕ) : (spectator n L).Finite :=
  Set.Finite.image2 _ (sums_finite h n) (sums_finite (sums_finite h n) n)

variable (M : Blocks X Y)

omit [DecidableEq X] [DecidableEq Y] in
theorem a_bound (i : Fin M.n) : Fintype.card (M.A i) ≤ Fintype.card X := by
  obtain ⟨b⟩ := amplitude_nonempty (M.beta i)
  apply le_trans _ (frame_bound M.L)
  exact Fintype.card_le_of_injective (fun a : M.A i => (⟨i,a,b⟩ : M.AB))
    (fun _ _ e => (Prod.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).1)

omit [DecidableEq X] [DecidableEq Y] in
theorem c_bound (i : Fin M.n) : Fintype.card (M.C i) ≤ Fintype.card Y := by
  obtain ⟨a⟩ := amplitude_nonempty (M.eta i)
  apply le_trans _ (frame_bound M.R)
  exact Fintype.card_le_of_injective (fun c : M.C i => (⟨i,a,c⟩ : M.AC))
    (fun _ _ e => (Prod.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).2)

omit [DecidableEq Y] in
theorem left_sums (h : In L (Channel.left M.rho)) (hn : Fintype.card X ≤ n)
    (i : Fin M.n) (b : M.B i) : M.p.mass i * (M.beta i).mass b ∈ sums n L := by
  rw [M.left_rho] at h
  have hv (a : M.A i) : M.leftWeight ⟨i,a,b⟩ ∈ L :=
    as_entries M.L h (fun x => mul_ne_zero
      (mul_ne_zero (M.p.mass_ne_zero _) ((M.eta _).mass_ne_zero _))
      ((M.beta _).mass_ne_zero _)) _
  have hu := sum_mem (u := fun a : M.A i => M.p.mass i * (M.eta i).mass a * (M.beta i).mass b)
    hv ((a_bound M i).trans hn)
  rw [← Finset.sum_mul,← Finset.mul_sum,Amplitudes.total,mul_one] at hu
  exact hu

omit [DecidableEq X] in
theorem right_sums (h : In L (Channel.right M.rho)) (hn : Fintype.card X ≤ n)
    (i : Fin M.n) (c : M.C i) : M.p.mass i * (M.theta i).mass c ∈ sums n L := by
  rw [M.right_rho] at h
  have hv (a : M.A i) : M.rightWeight ⟨i,a,c⟩ ∈ L :=
    as_entries M.R h (fun x => mul_ne_zero
      (mul_ne_zero (M.p.mass_ne_zero _) ((M.eta _).mass_ne_zero _))
      ((M.theta _).mass_ne_zero _)) _
  have hu := sum_mem (u := fun a : M.A i => M.p.mass i * (M.eta i).mass a * (M.theta i).mass c)
    hv ((a_bound M i).trans hn)
  rw [← Finset.sum_mul,← Finset.mul_sum,Amplitudes.total,mul_one] at hu
  exact hu

omit [DecidableEq X] in
theorem spectator_mem (h : In L (Channel.right M.rho)) (hx : Fintype.card X ≤ n)
    (hy : Fintype.card Y ≤ n) (i : Fin M.n) (c : M.C i) :
    (M.theta i).mass c ∈ spectator n L := by
  have hu := right_sums M h hx i
  have hp : M.p.mass i ∈ sums n (sums n L) := by
    simpa only [← Finset.mul_sum,Amplitudes.total,mul_one] using
      sum_mem hu ((c_bound M i).trans hy)
  refine ⟨_,hu c,_,hp,?_⟩
  exact mul_div_cancel_left₀ _ (M.p.mass_ne_zero i)

end Spectra
end Holant.Channel.Filtration