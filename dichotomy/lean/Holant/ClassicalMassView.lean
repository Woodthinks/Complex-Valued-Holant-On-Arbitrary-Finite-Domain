import Holant.ClassicalMassPosition
import Holant.ClassicalMassJoint

/-!
# Matched tests at all projected slot subsets

Uniformity follows from the controlled physical cut itself. A
nonzero branch only needs one scalar normalizing its trace.
-/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Mass

open Conditional Change Assembly Slot Slot.Array Replay Filtration.Spectra

variable {I : Type} [Fintype I] [DecidableEq I] {B J : I → Type}
  [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] [∀ i, DecidableEq (B i)] [∀ i, Fintype (J i)]
  {E : ∀ i, J i → Op (B i)} (L : ∀ i, Grid (E i))
  {f : Config B → ℂ} {α C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  {P : ∀ i, Placement C D (B i)} {R : ∀ i, Placement α D (B i)}
  {K : ∀ i, Op (B i)} {A : Audience α D} {Z : Set ℂ} {n : ℕ}

variable (H : Physical S) (hf : Available P S f)
    (h : ∀ t, Licensed A (R t) S (P t) (K t) (E t))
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

end Mass

end Holant.Pauli

