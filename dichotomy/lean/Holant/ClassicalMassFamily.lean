import Holant.ClassicalMassCut
import Holant.ChannelFlagScanRecover

/-!
# Arithmetic witnesses for the entire controlled marginal

The nonzero spectra of the input and a single dimension bound suffice.
This construction handles all choices of licensed local grids at once.
-/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Mass

open Conditional Change Assembly Slot Slot.Array Replay Filtration.Spectra


def tables (n : ℕ) (Z : Set ℂ) := cutList n (base n (singles n Z))

def scan (n : ℕ) (Z : Set ℂ) := Z ∪ singles n Z ∪ tests n (tables n Z)

theorem scan_finite {Z : Set ℂ} (h : Z.Finite) (n : ℕ) : (scan n Z).Finite :=
  (h.union (singles_finite h n)).union
    (tests_finite (cutList_finite (sums_finite ((singles_finite h n).insert 0) n) n) n)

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


variable [∀ i, DecidableEq (J i)]
    (hs : ∀ t, SupportOf (reduced f (Change.Bundle.one B t)) (K t))
    (hr : Supports A R E f)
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

end Mass

end Holant.Pauli

