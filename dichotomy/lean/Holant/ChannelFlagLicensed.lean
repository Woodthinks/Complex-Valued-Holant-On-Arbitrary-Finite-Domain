import Holant.ChannelFlagRoute
import Holant.ClassicalBranchRank

/-!
# Full support inside a licensed slot

The replay condition is imposed on the actual physical support test.
The proof first compresses that test to the selected incidence, then
takes the spectator trace to obtain the actual one-position marginal.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Channel.Filtration
namespace Positive

open Matrix Finset Holant.Pauli Holant.Pauli.Conditional Holant.Pauli.Change
open Holant.Pauli.Slot Holant.Pauli.Slot.Array
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {H : Type} [Fintype H] [DecidableEq H]
  {B J : H → Type} [∀ t, Fintype (B t)] [∀ t, Fintype (J t)]
  {E : ∀ t, J t → Op (B t)} (L : ∀ t, Grid (E t))
  (f : Config B → ℂ) (a : Config J) (t : H) (i : (L t).I)

open Holant.Cook.Directed Holant.Pauli.Assembly Holant.Pauli.Replay

variable [∀ t, Nonempty (B t)] [∀ t, DecidableEq (B t)] [∀ t, DecidableEq (J t)]
  {α C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  {P : ∀ t, Placement C D (B t)} {K : ∀ t, Op (B t)}
  {A : Audience α D} {R : ∀ t, Placement α D (B t)} {f}

variable (Hphys : Pauli.Physical S) (hf : Available P S f)
    (h : ∀ t, Licensed A (R t) S (P t) (K t) (E t))
    (hs : ∀ t, SupportOf (reduced f (Change.Bundle.one B t)) (K t))
    (hr : ∀ b, A.single (R t) (powerAt (reduced_psd (project E f b) (Change.Bundle.one B t)) 0))
    (hn : localKet L f a ≠ 0)

include Hphys hf h hs hr hn in
theorem licensed_project :
    powerAt (reduced_psd (project E f a) (Change.Bundle.one B t)) 0 = E t (a t) := by
  have he (j : H) := (h j).sectors
  have hc := project_cover he (f := f) (fun j => (h j).total.symm ▸ hs j) t
  rw [(h t).total] at hc
  have hl : project E f a ≠ 0 := by
    rw [← restore L f a]
    intro hz
    have hx := congrArg (fun v => (Slot.Array.chart L a)ᴴ *ᵥ v) hz
    have hi : (Slot.Array.chart L a)ᴴ * Slot.Array.chart L a = 1 := (grid L).iso a
    rw [Matrix.mulVec_mulVec,hi,Matrix.one_mulVec,Matrix.mulVec_zero] at hx
    exact hn hx
  let M := fun b => reduced (project E f b) (Change.Bundle.one B t)
  have hp (b : Config J) : (M b).PosSemidef := reduced_psd _ _
  have hg := (projected Hphys he (fun j => (h j).gate) hf).marginal (single P t)
  exact (h t).same_block hp hc (copy_supports Hphys (family_sectors he) hp hg).1
    hr (fun b => b t) (fun b => project_inside he f b t) a (nonzero_marginal _ hl)

include Hphys hf h hs hr hn in
theorem licensed_group :
    (reduced (groupedKet L f a) (Change.Bundle.one (Grouped L a) t)).PosDef := by
  have hu := licensed_project L a t Hphys hf h hs hr hn
  rw [← (L t).supp] at hu
  exact intrinsic ((L t).iso (a t)) (reduced_psd _ _) (reduced_psd _ _)
    (project_reduced E f a (K := Grouped L a) (fun u => (L u).V (a u))
      (fun u => (L u).iso _) (fun u => (L u).supp _) t) hu

include Hphys hf h hs hr hn in
theorem licensed_slot :
    (reduced (localKet L f a) (Change.Bundle.one (Row L a) ⟨t,i⟩)).PosDef :=
  full_slot L f a t i (licensed_group L a t Hphys hf h hs hr hn)

end Positive
end Holant.Channel.Filtration