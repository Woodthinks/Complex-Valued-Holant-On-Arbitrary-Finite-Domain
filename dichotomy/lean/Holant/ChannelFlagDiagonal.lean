import Holant.ChannelFlagUnitPalette
import Holant.ChannelFlagLocalAxis
import Holant.ChannelFlagListAlgebra
import Holant.ChannelFlagScanSpectra
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Diagonal one-port marginals and their finite spectra

Knowing all other labels determines the last one. Thus no cross
terms remain between distinct total labels after a one-port reduction.
Uniformity makes each summand diagonal; unit phases leave only bounded
sums of squared moduli from the finite palette.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Channel.Filtration
namespace Local
open Finset Matrix Pauli.Change Pauli.Change.Bundle
open scoped Classical
variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D]
  {p : I → D → D} {f : Data ℂ I D}

theorem Uniform.offdiag (hf : Uniform p f) (i : I) (a b : D) (h : a ≠ b) :
    reduced f (focus D i) a b = 0 := by
  have ht : Traceless (p i) (Matrix.single b a 1) := by
    intro t
    refine sum_eq_zero fun j _ => ?_
    by_cases e : j = b
    · subst j
      simp [h]
    simp [Ne.symm e]
  have he := hf i _ ht
  rw [axis_pairing] at he
  rw [sum_eq_single_of_mem b (mem_univ _)] at he
  · rw [sum_eq_single_of_mem a (mem_univ _)] at he
    · simpa [Matrix.single_apply] using he
    intro t _ ht
    simp [ht.symm]
  intro j _ hj
  exact sum_eq_zero fun k _ => by simp [hj.symm]

theorem Determined.split_marginal (hf : Determined p f) (i : I) (a b : D) :
    reduced f (focus D i) a b =
      ∑ t, reduced (part p t f) (focus D i) a b := by
  simp only [reduced_entry _ (focus D i) (rest D i) rfl]
  rw [sum_comm (s := (univ : Finset (I → D)))]
  refine sum_congr rfl fun z _ => ?_
  let x := (cut D i).symm (a,z)
  let y := (cut D i).symm (b,z)
  change f x * star (f y) = ∑ t, part p t f x * star (part p t f y)
  by_cases hx : f x = 0
  · simp [part,hx]
  by_cases hy : f y = 0
  · simp [part,hy]
  have hw : (rest D i).read x = (rest D i).read y :=
    ((focus D i).read_split _ rfl a z).2.trans ((focus D i).read_split _ rfl b z).2.symm
  have he (j) (hj : j ≠ i) : p j (x j) = p j (y j) :=
    congrArg _ (((rest D i).eq _ _).mp hw j (by simp [hj]))
  have et : labels p x = labels p y := by
    funext j
    by_cases hj : j = i
    · subst j
      exact hf i x y hx hy he
    exact he j hj
  rw [sum_eq_single_of_mem (labels p y) (mem_univ _)]
  · simp [part,et]
  intro t _ ht
  simp [part,ht.symm]

theorem Determined.diagonal (hf : Determined p f)
    (hu : ∀ t,Uniform p (part p t f)) (i : I) :
    reduced f (focus D i) = Matrix.diagonal (fun a => reduced f (focus D i) a a) := by
  ext a b
  rw [Matrix.diagonal_apply]
  split
  · subst b
    rfl
  next he =>
    rw [hf.split_marginal]
    exact sum_eq_zero fun t _ => (hu t).offdiag _ _ _ he

end Local
end Holant.Channel.Filtration
/-!
# A bounded list of one-incidence spectra
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Holant.Channel.Filtration.Spectra
open Finset Local Matrix Pauli.Change
open scoped Classical

def margins (D : Type) [Fintype D] (b : ℕ) (M : Finset ℂ) : Set ℂ :=
  sums (Fintype.card D ^ b) ((fun z : ℂ => z * star z) '' (M : Set ℂ))

variable (D : Type) [Fintype D] (b : ℕ) {M : Finset ℂ}

theorem margins_finite (M : Finset ℂ) : (margins D b M).Finite :=
  sums_finite (M.finite_toSet.image _) _

theorem margins_alg (h : ∀ z ∈ M, IsAlgebraic ℚ z) : Algebraic (margins D b M) := by
  refine Algebraic.sums ?_ _
  rintro _ ⟨z,hz,rfl⟩
  exact (h z hz).mul (IsAlgebraic.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom (h z hz))

variable {D b} [DecidableEq D] [Nonempty D] {I : Type} [Fintype I] [DecidableEq I]
   {p : I → D → D} {f : Data ℂ I D}

theorem margin_bound (hn : Fintype.card I ≤ b) (hd : Determined p f)
    (hu : ∀ t,Uniform p (part p t f)) (hm : EntryPalette M f) (i : I) :
    In (margins D b M) (reduced f (focus D i)) := by
  intro z hz _
  rw [hd.diagonal hu,spectrum_diagonal] at hz
  obtain ⟨a,rfl⟩ := hz
  change reduced f (focus D i) a a ∈ margins D b M
  rw [reduced_entry f (focus D i) (rest D i) rfl]
  have hcard : Fintype.card (Slice (fun _ : I => D) ({i}ᶜ : Finset I)) ≤ Fintype.card D ^ b := by
    have he : Fintype.card (D × Slice (fun _ : I => D) ({i}ᶜ : Finset I)) =
        Fintype.card D ^ Fintype.card I := by
      rw [← Fintype.card_congr (cut D i)]
      change Fintype.card (I → D) = _
      rw [Fintype.card_fun]
    let e : Slice (fun _ : I => D) ({i}ᶜ : Finset I) ↪ D × Slice (fun _ : I => D) ({i}ᶜ : Finset I) :=
      ⟨fun x => (a,x),fun _ _ h => congrArg Prod.snd h⟩
    exact (Fintype.card_le_of_embedding e).trans (he.le.trans
      (Nat.pow_le_pow_right Fintype.card_pos hn))
  refine sum_mem (fun y => ?_) hcard
  let x := (cut D i).symm (a,y)
  obtain ⟨c,hc,ht⟩ := hm x
  refine ⟨_,ht,?_⟩
  change c * f x * star (c * f x) = f x * star (f x)
  rw [star_mul]
  calc
    _ = star c * c * (f x * star (f x)) := by ring
    _ = _ := by rw [hc,one_mul]

end Holant.Channel.Filtration.Spectra
