import Holant.ClassicalScanRay

/-!
# Uniform arithmetic tests on the current grid

Saturation of the projected support is sufficient for recovering every
cut. Hence the common finite scalar menu applies before the terminal
grid has been chosen.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Mass.Scan

open Conditional Change Assembly Slot Slot.Array Replay Filtration.Spectra

variable {I : Type} [Fintype I] [DecidableEq I] {B J : I → Type}
  [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] [∀ i, DecidableEq (B i)] [∀ i, Fintype (J i)]
  {E : ∀ i, J i → Op (B i)} (L : ∀ i, Grid (E i))
  {f : Config B → ℂ} {α C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  {P : ∀ i, Placement C D (B i)} {R : ∀ i, Placement α D (B i)}
  {K : ∀ i, Op (B i)} {A : Audience α D} {Z : Set ℂ} {n : ℕ}

theorem position_in [∀ i, DecidableEq (J i)] (H : Physical S) (hf : Available P S f)
    (h : ∀ t, Panel S (P t) (K t) (E t))
    (hs : ∀ t, SupportOf (reduced f (Change.Bundle.one B t)) (K t))
    (hg : ∀ t s, ((P t).pair (P t)).Allows S ((L t).gate s))
    (hr : ∀ t, Saturated E f t)
    (a : Config J) (hn : localKet L f a ≠ 0)
    (hl : ∀ t, In Z (reduced (project E f a) (Change.Bundle.one B t)))
    (hx : ∀ t, Fintype.card (B t) ≤ n) (j : Positions L) :
    In (base n Z) (reduced (localKet L f a) (Change.Bundle.one (Row L a) j)) := by
  obtain ⟨t,i⟩ := j
  have ht := hl t
  rw [project_reduced E f a (K := Grouped L a) (fun u => (L u).V (a u))
    (fun u => (L u).iso _) (fun u => (L u).supp _) t] at ht
  have hu : In Z (reduced (Filtration.Positive.groupedKet L f a)
      (Change.Bundle.one (Grouped L a) t)) :=
    (embedding ((L t).iso (a t)) (reduced_psd _ _)).mp ht
  obtain ⟨b,hb,he⟩ := Saturated.scale L a t H hf h hs (hr t) hn
  obtain ⟨z,M,hm,_,hm',_⟩ := Filtration.Positive.incidence (L t) H
    (reduced_psd f (Change.Bundle.one B t)) ((single P t).marginal hf) (h t).sectors
    (h t).gate ((h t).total.symm ▸ hs t) (fun k => hg t {k}) (a t)
  have hp : reduced (Filtration.Positive.groupedKet L f a) (Change.Bundle.one (Grouped L a) t) =
      (b⁻¹ * z) • Change.kron M := by
    rw [mul_smul,← hm',he,inv_smul_smul₀ hb.ne']
  rw [hp] at hu
  rw [Filtration.Positive.read_slot,hp,Matrix.submatrix_smul,Pi.smul_apply,Pi.smul_apply,
    left_smul,Filtration.Positive.slot_trace,smul_smul]
  exact factor_spectrum (fun k => (hm k).posSemidef) hu i
    ((Fintype.card_le_of_surjective _ (Change.Bundle.view ((L t).T (a t)) (Other i)).onto).trans
      ((width (L t) (a t)).trans (hx t)))

variable (H : Physical S) (hf : Available P S f)
    (h : ∀ t, Panel S (P t) (K t) (E t))
    (hg : ∀ t s, ((P t).pair (P t)).Allows S ((L t).gate s))

include H hf h hg in
theorem local_matched (a : Config J) {c : ℂ} (hc : c ≠ 0) (hu : NormOne (c • localKet L f a))
    (j : Positions L) (s : Finset (Positions L)) (hj : j ∉ s) :
    Matched (reduced (c • localKet L f a) ((Change.Bundle.view (Row L a) s).add j hj)) := by
  obtain ⟨t,i⟩ := j
  have he (u : I) := (h u).sectors
  have hk (u : I) := (h u).gate
  have hm := Spread.table_gate (L := L) t H he hk hg hf i s
  have hp := Conditional.selected H (family_sectors he) (copied_family H hk) hm a
  have ht := reduced_trace _ ((Change.Bundle.view (Row L a) s).add ⟨t,i⟩ hj) hu
  have hv := reduced_psd (c • localKet L f a) ((Change.Bundle.view (Row L a) s).add ⟨t,i⟩ hj)
  rw [reduced_scale] at hv ht ⊢
  exact ((shown L f t i s he hj a).rescale (Slot.Array.scaled hc)).matched hv
    (chart_iso ((L t).iso _) i) ht hp

include H hf h hg in
theorem view_in (a : Config J) (hn : localKet L f a ≠ 0)
    (hi : Fintype.card (Positions L) ≤ n) (hx : Fintype.card (Config B) ≤ n)
    (hp : ∀ j, In Z (reduced (localKet L f a) (Change.Bundle.one (Row L a) j)))
    (j : Positions L) (s : Finset (Positions L)) :
    In (jointList n Z) (reduced (localKet L f a) (Change.Bundle.view (Row L a) s)) := by
  obtain ⟨c,hc,hu⟩ := normalize hn
  exact joint_in j hp ((width (grid L) a).trans hx) hi hu (local_matched L H hf h hg a hc hu) s

variable [∀ i, DecidableEq (J i)]
    (hs : ∀ t, SupportOf (reduced f (Change.Bundle.one B t)) (K t))
    (hr : ∀ t, Saturated E f t)
    (hl : ∀ t, In Z (reduced f (Change.Bundle.one B t)))
    (hx : ∀ t, Fintype.card (B t) ≤ n)
    (hk : Fintype.card I ≤ n) (hy : Fintype.card (Config B) ≤ n)
    (hw : Fintype.card (Config B × Config B) ≤ n)
    (hi : Fintype.card (Positions L) ≤ n)

include H hf h hg hs hr hl hx hk hy hw hi in
theorem family_in (t : I) (i : (L t).I) (s : Finset (Positions L))
    (hj : (⟨t,i⟩ : Positions L) ∉ s) :
    Filtration.Spectra.Family n (tables n Z) (family E) (table L f t i s) := by
  have he (u : I) := (h u).sectors
  have hc (u : I) := (h u).gate
  have hs' (u : I) : SupportOf (reduced f (Change.Bundle.one B u)) (∑ j, E u j) :=
    (h u).total.symm ▸ hs u
  have hb := (family_sectors he).bound.trans hy
  have hm := marginal_in H he hc hs' hf hl hx hb hk
  have hu (a : Config J) (ha : localKet L f a ≠ 0) :=
    position_in L H hf h hs hg hr a ha (hm a) hx
  have hv (a : Config J) := table_in L (f := f) (Z := base n (singles n Z)) he a t i s hj hy
    (hx t) (fun ha => hu a ha ⟨t,i⟩)
    (fun ha => view_in L H hf h hg a ha hi hy (hu a ha) ⟨t,i⟩ s)
  have hp (a : Config J) : (table L f t i s a).PosSemidef :=
    (shown L f t i s he hj a).positive (reduced_psd _ _)
  exact ⟨family_sectors he,hp,fun a => (hv a).1,fun a => (hv a).2,
    joint_spectrum H (family_sectors he) (fun a => left_pos (hp a))
      (Spread.close (Spread.table_gate (L := L) t H he hc hg hf i s)),hx t,hy,hw⟩

end Mass.Scan

end Holant.Pauli

