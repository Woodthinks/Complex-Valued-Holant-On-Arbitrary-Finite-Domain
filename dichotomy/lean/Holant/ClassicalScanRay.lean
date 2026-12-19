import Holant.ClassicalScanAt

/-!
# Spectra after a stationary support probe

The common ray and the position densities follow from saturation at one
incidence. No claim on the order in which the other incidences were
refined is necessary.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Pauli
namespace Slot.Array

open Matrix Channel Filtration.Positive Conditional Change Assembly Cook.Directed
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {H : Type} [Fintype H] [DecidableEq H]
  {B J : H → Type} [∀ t, Fintype (B t)] [∀ t, Fintype (J t)]
  {E : ∀ t, J t → Op (B t)} (L : ∀ t, Grid (E t))
  (f : Config B → ℂ) (a : Config J) (t : H) (i : (L t).I)
variable [∀ t, Nonempty (B t)] [∀ t, DecidableEq (B t)] [∀ t, DecidableEq (J t)]
  {α C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  {P : ∀ t, Placement C D (B t)} {K : ∀ t, Op (B t)}
  {f}

variable (Hphys : Pauli.Physical S) (hf : Available P S f)
    (h : ∀ t, Panel S (P t) (K t) (E t))
    (hs : ∀ t, SupportOf (reduced f (Change.Bundle.one B t)) (K t))
    (hr : Saturated E f t)
    (hn : localKet L f a ≠ 0)

include Hphys hf h hs hr hn in
theorem Saturated.scale :
    ∃ c : ℂ, 0 < c ∧
      ((L t).V (a t))ᴴ * reduced f (Change.Bundle.one B t) * (L t).V (a t) =
        c • reduced (groupedKet L f a) (Change.Bundle.one (Grouped L a) t) := by
  let V := (L t).V (a t)
  let M := fun b => reduced (project E f b) (Change.Bundle.one B t)
  have hp (b : Config J) : (M b).PosSemidef := reduced_psd _ _
  have he (j : H) := (h j).sectors
  have hg := (projected Hphys he (fun j => (h j).gate) hf).marginal (single P t)
  have hl : project E f a ≠ 0 := by
    rw [← restore L f a]
    intro hz
    have hx := congrArg (fun v => (Slot.Array.chart L a)ᴴ *ᵥ v) hz
    have hi : (Slot.Array.chart L a)ᴴ * Slot.Array.chart L a = 1 := (grid L).iso a
    rw [Matrix.mulVec_mulVec,hi,Matrix.one_mulVec,Matrix.mulVec_zero] at hx
    exact hn hx
  have hu := hr a hl
  unfold branchSupport at hu
  rw [← (L t).supp] at hu
  let N := fun b => Vᴴ * M b * V
  have e : N a = reduced (groupedKet L f a) (Change.Bundle.one (Grouped L a) t) := by
    have heq : M a = expand V (reduced (groupedKet L f a) (Change.Bundle.one (Grouped L a) t)) :=
      project_reduced E f a (K := Grouped L a) (fun u => (L u).V (a u))
        (fun u => (L u).iso _) (fun u => (L u).supp _) t
    have hi : Vᴴ * V = 1 := (L t).iso _
    unfold N
    rw [heq,Channel.expand,← Matrix.mul_assoc,← Matrix.mul_assoc,hi,Matrix.one_mul,
      Matrix.mul_assoc,hi,Matrix.mul_one]
  have hn' : (N a).PosDef := e.symm ▸ hr.full L t a hn
  obtain ⟨c,hc,eq⟩ := sum_ray N (fun b => (hp b).conjTranspose_mul_mul_same V) hn'
    (compressed_ray (family_sectors he) hp (compare_test Hphys hg hg) ((L t).iso _) hu)
  refine ⟨c,hc,?_⟩
  rw [mixture f t he ((L t).iso _) ((L t).supp _) (fun u => by rw [(h u).total]; exact (hs u).fixed),
    ← e]
  exact eq

include Hphys hf h hs hr hn in
theorem Saturated.axis {M : ∀ i, Op ((L t).T (a t) i)} {z : ℂ}
    (hm : ∀ i, (M i).PosDef)
    (he : ((L t).V (a t))ᴴ * reduced f (Change.Bundle.one B t) * (L t).V (a t) =
      z • Change.kron M) :
    ∃ c : ℂ, 0 < c ∧ reduced (localKet L f a) (Change.Bundle.one (Row L a) ⟨t,i⟩) =
      c • M i := by
  obtain ⟨b,hb,eq⟩ := Saturated.scale L a t Hphys hf h hs hr hn
  have e : reduced (groupedKet L f a) (Change.Bundle.one (Grouped L a) t) =
      (b⁻¹ * z) • Change.kron M := by
    rw [mul_smul,← he,eq,inv_smul_smul₀ hb.ne']
  have em : reduced (localKet L f a) (Change.Bundle.one (Row L a) ⟨t,i⟩) =
      (b⁻¹ * z * trace (restMap M i)) • M i := by
    rw [read_slot,e,Matrix.submatrix_smul,Pi.smul_apply,Pi.smul_apply,left_smul,slot_trace,smul_smul]
  exact ⟨_,ray_positive (full_slot L f a t i (hr.full L t a hn)) (hm i) em,em⟩

end Slot.Array

end Holant.Pauli

