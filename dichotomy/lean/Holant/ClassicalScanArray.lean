import Holant.ClassicalArrayTerminal
import Holant.ClassicalScanCriterion

/-!
# Testing actual primal branches and cuts of a local ket

One simultaneous support test on one incidence either refines the
label decomposition or shows full support inside every live tuple.
With these full supports, each controlled cut has the alternatives
of the register and factor test.
-/

set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot.Array

open Change Conditional Replay Assembly Filtration.Positive

variable {H : Type} [Fintype H] [DecidableEq H] {B J : H → Type}
  [∀ t, Fintype (B t)] [∀ t, Nonempty (B t)] [∀ t, DecidableEq (B t)]
  [∀ t, Fintype (J t)] {E : ∀ t, J t → Op (B t)} (L : ∀ t, Grid (E t)) {f : Config B → ℂ}
  (t : H) (i : (L t).I) (s : Finset (Positions L))
  {α C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  {P : ∀ t, Placement C D (B t)} {K : ∀ t, Op (B t)}
  {A : Audience α D} {R : ∀ t, Placement α D (B t)}

def branchSupport (E : ∀ t, J t → Op (B t)) (f : Config B → ℂ) (t : H) (a : Config J) :=
  powerAt (reduced_psd (project E f a) (Change.Bundle.one B t)) 0

def Saturated (E : ∀ t, J t → Op (B t)) (f : Config B → ℂ) (t : H) : Prop :=
  ∀ a, project E f a ≠ 0 → branchSupport E f t a = E t (a t)

variable [∀ t, DecidableEq (J t)]
  (Hphys : Physical S) (hf : Available P S f)
  (h : ∀ t, RegisterAt A (R t) S (P t) (K t) (E t))
  (hs : ∀ t, SupportOf (reduced f (Change.Bundle.one B t)) (K t))
  (hn : ∀ t, K t ≠ 0)
  (k : ∀ t, (L t).Ready (Grid.allowed (P t) S A (R t)))
  (hr : ∀ b, A.single (R t) (branchSupport E f t b))
  (hw : Recoverable A (R t) (Center.retain (family E) (table L f t i s)))

include Hphys hf h hs hr in
theorem label_probe :
    RegisterAt A (R t) S (P t) (K t) (named (branchSupport E f t)) ∧
    (Fintype.card (J t) < Fintype.card (Name (branchSupport E f t)) ∨ Saturated E f t) := by
  have he (j : H) := (h j).sectors
  have hc := project_cover he (f := f) (fun j => (h j).total.symm ▸ hs j) t
  rw [(h t).total] at hc
  let M := fun b => reduced (project E f b) (Change.Bundle.one B t)
  have hp (b : Config J) : (M b).PosSemidef := reduced_psd _ _
  have hg := (projected Hphys he (fun j => (h j).gate) hf).marginal (single P t)
  obtain ⟨hk,ht⟩ := (h t).split_support hp hc (copy_supports Hphys (family_sectors he) hp hg).1
    hr (fun b => b t) (fun b => project_inside he f b t)
  exact ⟨hk,ht.imp_right fun hu a hl => hu a (nonzero_marginal _ hl)⟩

variable (ht : (⟨t,i⟩ : Positions L) ∉ s)
  {c : Config J → ℂ} (hc : ∀ a, c a ≠ 0)
  (hu : ∀ a, localKet L f a ≠ 0 → NormOne (c a • localKet L f a))

omit [∀ t, DecidableEq (J t)] [∀ t, Fintype (J t)] in
theorem Saturated.full (hat : Saturated E f t) (a : Config J) (hn : localKet L f a ≠ 0) :
    (reduced (groupedKet L f a) (Change.Bundle.one (Grouped L a) t)).PosDef := by
  have hl : project E f a ≠ 0 := by
    rw [← restore L f a]
    intro hz
    have hx := congrArg (fun v => (Slot.Array.chart L a)ᴴ *ᵥ v) hz
    have hi : (Slot.Array.chart L a)ᴴ * Slot.Array.chart L a = 1 := (grid L).iso a
    rw [Matrix.mulVec_mulVec,hi,Matrix.one_mulVec,Matrix.mulVec_zero] at hx
    exact hn hx
  have hu := hat a hl
  unfold branchSupport at hu
  rw [← (L t).supp] at hu
  exact intrinsic ((L t).iso (a t)) (reduced_psd _ _) (reduced_psd _ _)
    (project_reduced E f a (K := Grouped L a) (fun u => (L u).V (a u))
      (fun u => (L u).iso _) (fun u => (L u).supp _) t) hu

omit [∀ t, DecidableEq (J t)] in
include Hphys hf h hs hn k hw hc hu in
theorem cut_probe (hat : Saturated E f t) :
    Grid.Outcome A (R t) S (P t) (K t) (L t) i (family E) (table L f t i s)
      (∀ a, table L f t i s a ≠ 0 → Terminal (cutState L t i s ht f c a)) := by
  have he (u : H) := (h u).sectors
  have hg (u : H) := (h u).gate
  have hv (u : H) (r : Finset (L u).I) :=
    ((k u).all (Grid.allowed_test (h u)) r).1
  have hp (b : Config J) (hb : localKet L f b ≠ 0) :=
    full_slot L f b t i (hat.full L t b hb)
  have hh := table_cover L f t i s he ht (fun u => (h u).total.symm ▸ hs u) hp
  rw [(h t).total] at hh
  have hm := Spread.table_gate (L := L) t Hphys he hg hv hf i s
  exact Grid.probe (V := arena P) (Q := arena P) (p := fun b : Config J => b t)
    (i := i) (U := fun b => Slice (Row L b) s) (T := cutState L t i s ht f c)
    Hphys (h t) (k t) (family_sectors he) (copied_family Hphys hg) hm hw hh (hn t)
    (table_inside L f t i s he ht) (raw L t i s ht hc hu he hp)

end Slot.Array

end Holant.Pauli

