import Holant.ClassicalArrayCover
import Holant.ClassicalPhysicalSpread
import Holant.ChannelFlagLicensed

/-!
# Simultaneous terminality at a fixed position

A physical cut is made once per position and complementary subset.
The same argument then applies at every live classical tuple, even
when the dimensions of the individual factors depend on the tuple.
-/

set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot.Array

open Change Conditional Replay Assembly

theorem scaled {c : ℂ} (hc : c ≠ 0) : 0 < c * star c :=
  lt_of_le_of_ne (mul_star_self_nonneg c) (Ne.symm (mul_ne_zero hc (star_ne_zero.mpr hc)))

variable {H : Type} [Fintype H] [DecidableEq H] {B J : H → Type}
  [∀ t, Fintype (B t)] [∀ t, Nonempty (B t)] [∀ t, DecidableEq (B t)]
  [∀ t, Fintype (J t)] {E : ∀ t, J t → Op (B t)} (L : ∀ t, Grid (E t)) {f : Config B → ℂ}
  (t : H) (i : (L t).I) (s : Finset (Positions L))
  {α C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  {P : ∀ t, Placement C D (B t)} {K : ∀ t, Op (B t)}
  {A : Audience α D} {R : ∀ t, Placement α D (B t)}

def cutState (ht : (⟨t,i⟩ : Positions L) ∉ s) (f : Config B → ℂ) (c : Config J → ℂ)
    (a : Config J) :=
  reduced (c a • localKet L f a) ((Change.Bundle.view (Row L a) s).add ⟨t,i⟩ ht)

variable (ht : (⟨t,i⟩ : Positions L) ∉ s)
  {c : Config J → ℂ} (hc : ∀ a, c a ≠ 0)
  (hu : ∀ a, localKet L f a ≠ 0 → NormOne (c a • localKet L f a))

include hc hu in
theorem raw (h : ∀ u, Sectors (E u))
    (hp : ∀ a, localKet L f a ≠ 0 →
      (reduced (localKet L f a) (Change.Bundle.one (Row L a) ⟨t,i⟩)).PosDef)
    (a : Config J) (ha : table L f t i s a ≠ 0) :
    (cutState L t i s ht f c a).PosSemidef ∧ trace (cutState L t i s ht f c a) = 1 ∧
      Nonempty (Presentation ((L t).position i (a t)) (cutState L t i s ht f c a)
        (table L f t i s a)) := by
  have hl := (table_live L f t i s h ht a (hp a)).mp ha
  refine ⟨reduced_psd _ _,reduced_trace _ _ (hu a hl),?_⟩
  rw [cutState,reduced_scale]
  exact ⟨(shown L f t i s h ht a).rescale (scaled (hc a))⟩

variable [∀ t, DecidableEq (J t)]
  (Hphys : Physical S) (hf : Available P S f)
  (h : ∀ t, Licensed A (R t) S (P t) (K t) (E t))
  (hs : ∀ t, SupportOf (reduced f (Change.Bundle.one B t)) (K t))
  (hn : ∀ t, K t ≠ 0)
  (k : ∀ t, (L t).Minimal (Grid.allowed (P t) S A (R t)))
  (hr : ∀ b, A.single (R t) (powerAt (reduced_psd (project E f b) (Change.Bundle.one B t)) 0))
  (hw : Recoverable A (R t) (Center.retain (family E) (table L f t i s)))

include Hphys hf h hs hn k hr hw hc hu in
theorem terminal (a : Config J) (ha : localKet L f a ≠ 0) :
    Terminal (cutState L t i s ht f c a) := by
  have he (u : H) := (h u).sectors
  have hg (u : H) := (h u).gate
  have hv (u : H) (r : Finset (L u).I) :=
    ((k u).1.all (Grid.allowed_test (h u).toRegisterAt) r).1
  have hp (b : Config J) :=
    Filtration.Positive.licensed_slot L b t i Hphys hf h hs hr
  have hh := table_cover L f t i s he ht (fun u => (h u).total.symm ▸ hs u) hp
  rw [(h t).total] at hh
  have hm := Spread.table_gate (L := L) t Hphys he hg hv hf i s
  exact Grid.criterion (V := arena P) (Q := arena P) (p := fun b : Config J => b t)
    (i := i) (U := fun b => Slice (Row L b) s) (T := cutState L t i s ht f c)
    Hphys (h t) (k t) (family_sectors he) (copied_family Hphys hg) hm hw hh (hn t)
    (table_inside L f t i s he ht) (raw L t i s ht hc hu he hp) a
      ((table_live L f t i s he ht a (hp a)).mpr ha)

end Slot.Array

end Holant.Pauli

