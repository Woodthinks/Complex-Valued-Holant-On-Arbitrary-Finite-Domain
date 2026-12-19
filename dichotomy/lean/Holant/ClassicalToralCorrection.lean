import Holant.EmpiricalPrepare
import Holant.ChannelFlagPower

/-!
# Incidence corrections from the fitted spectrum

The tilt variable is a log-density. Its action on a ket therefore has
the factor one half. Subtracting half of the log of a marginal has
the effect of applying its inverse fourth root on the occupied space.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Pauli
namespace Sites.Toral

open Matrix Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Holant.Pauli.Torus Channel.Filtration.Local
open scoped MatrixOrder ComplexOrder Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} (r : N.Toral)
  {v : V} (w z : Directions (r.localDirections v))

def adjust := w - (1/2 : ℝ) • z

def Corrects : Prop :=
  ∀ i, Mixing.realRotate (r.Q ⟨v,i⟩) (Real.exp ∘ (z i).val ∘ r.a ⟨v,i⟩) =
    reduced (r.output w) (Change.Bundle.one _ i)

def density (i : I v) :=
  reduced (r.expanded w) (Change.Bundle.one (fun _ : I v => D) i)

theorem density_pos (i : I v) : (r.density w i).PosSemidef :=
  reduced_psd _ _

variable [DecidableEq D]

theorem correction (H : Physical S) {k : ℕ}
    {B : Set (Submodule ℝ (D → ℝ))} (hb : ∀ p, r.directions p ∈ B)
    (hw : r.fitted w) (hk : Fintype.card (I v) ≤ k) :
    ∃ z, r.Corrects w z ∧ ∀ i x, (Real.exp ((z i).val (r.a ⟨v,i⟩ x)) : ℂ) ∈
      Weight.Empirical.list B (Fintype.card D) (Fintype.card D ^ k) := by
  choose b h g using r.fitted_spectrum H hw
  refine ⟨fun i => ⟨b i,(h i).1⟩,g,fun i x => ?_⟩
  exact (h i).mem (hb _) (Fintype.card_le_of_injective _
    (N.code ⟨v,i⟩).injective) (r.rows_le hk) x

omit [DecidableEq D] in
theorem rotated_power (h : r.Corrects w z) (t : ℝ) (i : I v) :
    let Q := System.localQ r.Q v i
    powerAt (reduced_psd (r.output w) (Change.Bundle.one _ i)) t =
      Mixing.realRotate Q (fun x => Real.exp (t * (z i).val (r.a ⟨v,i⟩ x))) := by
  let p : N.Kept ⟨v,i⟩ → ℂ := fun x => Real.exp ((z i).val (r.a ⟨v,i⟩ x))
  have he : powerSpecialization t ∘ p = fun x => (Real.exp (t * (z i).val (r.a ⟨v,i⟩ x)) : ℂ) := by
    funext x
    dsimp only [Function.comp_def,p]
    rw [powerSpecialization_real t (Real.exp_pos _).le, ite_eq_right (Real.exp_pos _).ne',
      mul_comm t, Real.exp_mul]
  rw [Filtration.Positive.power_rotate _ (r.Q ⟨v,i⟩) p (h i),he]
  rfl

theorem density_power (h : r.Corrects w z) (t : ℝ) (i : I v) :
    powerAt (r.density_pos w i) t * N.maps v i = N.maps v i *
      Mixing.realRotate (r.Q ⟨v,i⟩) (fun x => Real.exp (t * (z i).val (r.a ⟨v,i⟩ x))) := by
  have he : r.density w i = Channel.expand (N.maps v i)
      (reduced (r.output w) (Change.Bundle.one _ i)) :=
    Change.reduced_expand (N.maps v) (N.included v).iso (r.output w) i
  rw [powerAt_expand _ (reduced_psd _ _) ((N.included v).iso i) he.symm,r.rotated_power w z h t i]
  simp only [Channel.expand, Matrix.mul_assoc, (N.included v).iso i, Matrix.mul_one]

end Sites.Toral

end Holant.Pauli

