import Holant.ClassicalTurnSaturation

/-!
# From scalar slot densities to scalar incidence densities

Saturation ensures that all projected branches under the same
incidence label have the same marginal ray. This identifies the
ordinary incidence factors using only one projected branch.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli
namespace Slot.Array

open Matrix Channel Filtration.Positive Conditional Change Assembly Cook.Directed
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {H : Type} [Fintype H] [DecidableEq H]
  {B J : H → Type} [∀ t, Fintype (B t)] [∀ t, Fintype (J t)]
  {E : ∀ t, J t → Op (B t)} (L : ∀ t, Grid (E t))
  {f : Config B → ℂ} (a : Config J) (t : H)
  [∀ t, Nonempty (B t)] [∀ t, DecidableEq (B t)] [∀ t, DecidableEq (J t)]
  {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  {P : ∀ t, Placement C D (B t)} {K : ∀ t, Op (B t)}

variable (Hphys : Pauli.Physical S) (hf : Available P S f)
    (h : ∀ t, Panel S (P t) (K t) (E t))
    (hs : ∀ t, SupportOf (reduced f (Change.Bundle.one B t)) (K t))
    (hr : Saturated E f t)
    (hn : localKet L f a ≠ 0)

theorem kron_scalars {I : Type} [Fintype I] [DecidableEq I] (T : I → Type)
    [∀ i, DecidableEq (T i)] (b : I → ℂ) :
    Change.kron (fun i => b i • (1 : Op (T i))) =
      (∏ i, b i) • (1 : Op (Config T)) := by
  conv_rhs => rw [← kron_one]
  ext x y
  simp only [kron,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]

include Hphys hf h hs hr hn in
theorem Saturated.scalar_input
    (hg : ∀ i, ((P t).pair (P t)).Allows S ((L t).gate {i}))
    {c : ℂ} (hc : c ≠ 0)
    (hm : ∀ i : (L t).I, ∃ b : ℂ, 0 < b ∧
      reduced (c • localKet L f a) (Change.Bundle.one (Row L a) ⟨t,i⟩) = b • 1) :
    ∃ b : ℂ, 0 < b ∧ ((L t).V (a t))ᴴ * reduced f (Change.Bundle.one B t) * (L t).V (a t) =
      b • 1 := by
  obtain ⟨z,M,hp,hz,he,_⟩ := incidence (L t) Hphys (reduced_psd f (Change.Bundle.one B t))
    ((single P t).marginal hf) (h t).sectors (h t).gate ((h t).total.symm ▸ hs t) hg (a t)
  have hi (i : (L t).I) : ∃ d : ℂ, 0 < d ∧ M i = d • 1 := by
    obtain ⟨b,hb,eq⟩ := hm i
    obtain ⟨q,hq,ef⟩ := Saturated.axis L a t i Hphys hf h hs hr hn hp he
    rw [reduced_scale,ef,smul_smul] at eq
    have hd := mul_pos (scaled hc) hq
    exact ⟨_,mul_pos (inv_pos.mpr hd) hb,by rw [mul_smul,← eq,inv_smul_smul₀ hd.ne']⟩
  choose d hd ed using hi
  exact ⟨_,mul_pos hz (Finset.prod_pos (s := Finset.univ) (f := d) fun i _ => hd i),by
    rw [he,funext ed,kron_scalars,smul_smul]⟩

include Hphys hf h hs hr hn in
theorem Saturated.scalar_output {b : ℂ} (hb : 0 < b)
    (he : ((L t).V (a t))ᴴ * reduced f (Change.Bundle.one B t) * (L t).V (a t) = b • 1) :
    ∃ q : ℂ, 0 < q ∧ reduced (project E f a) (Change.Bundle.one B t) =
      q • E t (a t) := by
  obtain ⟨c,hc,eq⟩ := Saturated.scale L a t Hphys hf h hs hr hn
  have hu : reduced (groupedKet L f a) (Change.Bundle.one (Grouped L a) t) =
      (c⁻¹ * b) • 1 := by
    rw [mul_smul,← he,eq,inv_smul_smul₀ hc.ne']
  refine ⟨_,mul_pos (inv_pos.mpr hc) hb,?_⟩
  rw [project_reduced E f a (K := Grouped L a) (fun u => (L u).V (a u))
    (fun u => (L u).iso _) (fun u => (L u).supp _) t]
  erw [hu,expand_scalar,Channel.expand,Matrix.mul_one,(L t).supp]

end Slot.Array

end Holant.Pauli

