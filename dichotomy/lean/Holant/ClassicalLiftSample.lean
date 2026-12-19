import Holant.ClassicalTurnClosed
import Holant.ClassicalLiftResult

/-!
# Uniform matrix transfers at two specified slots of a vertex
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped Kronecker Classical MatrixOrder ComplexOrder

namespace Slot.Array

open Hilbert Route Transition Conditional Change

variable {H D : Type} [Fintype H] [DecidableEq H] [Fintype D] [Nonempty D] [DecidableEq D]
  {J : H → Type} [∀ t, Fintype (J t)] {E : ∀ t, J t → Op D}
  (L : ∀ t, Grid (E t)) (f : Config (fun _ : H => D) → ℂ)
  (i j : Positions L) (a : Config J)
  (h : ∀ t, Sectors (E t)) (ne : i ∉ ({j} : Finset (Positions L)))

abbrev endpoint := (L i.1).position i.2 (a i.1)

abbrev source := (L i.1).matrixSector i.2 (a i.1)

def sample := test (two L f i.1 i.2 j.1 j.2 a)
    ((L i.1).gate {i.2}) ((L j.1).gate {j.2})

def flow (M : Matrix (Row L a i) (Row L a j) ℂ) :=
  bridge (endpoint L i a) (endpoint L j a) M

include h ne in
theorem sample_zero (e : localKet L f a = 0) :
    Represents (sample L f i j a) 0 := by
  have eq : pairState L f i.1 i.2 j.1 j.2 ne a = 0 := by
    rw [pairState,e,reduced]
    have hx : ∀ {s : Finset (Positions L)} {X Y : Type}
        (A : Change.Bundle (Row L a) s X) (B : Change.Bundle (Row L a) sᶜ Y),
        unfoldAt 0 A B rfl = 0 := fun _ _ => rfl
    rw [hx,Matrix.zero_mul]
  have hz (U : Op (Row L a i × Row L a j)) (hu : U = 0) :
      expose (endpoint L i a) (endpoint L j a) U = 0 := by
    have h0 : padded (Slot.rest ((L i.1).T (a i.1)) i.2) (Slot.rest ((L j.1).T (a j.1)) j.2) U = 0 := by
      subst U
      ext ⟨⟨_,_⟩,⟨_,_⟩⟩ ⟨⟨_,_⟩,⟨_,_⟩⟩
      rw [padded_apply,Matrix.zero_apply,zero_mul,Matrix.zero_apply]
    rw [expose,h0,Channel.expand,Matrix.mul_zero,Matrix.zero_mul]
  rw [sample,two_eq L f i.1 i.2 j.1 j.2 ne a h]
  erw [hz _ eq,smul_zero,test_zero]
  exact Represents.zero

include h ne in
theorem sample_scale {c z : ℂ} (hc : c ≠ 0) (hz : 0 < z)
    {M : Op (Row L a i × Row L a j)} {A : Route.Map (D × D) (D × D)}
    (he : reduced (c • localKet L f a) ((Change.Bundle.one (Row L a) j).add i ne) = z • M)
    (hv : Represents (test (expose (endpoint L i a) (endpoint L j a) M)
      ((L i.1).gate {i.2}) ((L j.1).gate {j.2})) A) :
    Represents (sample L f i j a) A := by
  have eq : pairState L f i.1 i.2 j.1 j.2 ne a = ((c * star c)⁻¹ * z) • M := by
    rw [mul_smul,← he,reduced_scale,inv_smul_smul₀ (scaled hc).ne']
    rfl
  rw [sample,two_eq L f i.1 i.2 j.1 j.2 ne a h,eq,expose_scalar]
  exact (hv.scale_test (mul_pos (inv_pos.mpr (scaled hc)) hz)).scale_test
    (pair_positive L i.1 i.2 j.1 j.2 a)

include h ne in
theorem sample_pure {c : ℂ} (u : Ready (c • localKet L f a)) (Q : Paired (c • localKet L f a) i j)
    (hq : Slot.Toral.Proportional Q.W) :
    Represents (sample L f i j a) (C (flow L i j a Q.W) (flow L i j a Q.W)ᴴ) := by
  have hc : c ≠ 0 := fun e => ready_live u (by rw [e,zero_smul])
  refine sample_scale L f i j a h ne hc Q.positive (M := shell Q.W) Q.image ?_
  have hp := (L i.1).position_iso i.2 (a i.1)
  have ht := (L j.1).position_iso j.2 (a j.1)
  exact Represents.step (bridge_step hp ht hq) (space_positive _) (unit_formula hp ht hq
    ((L i.1).on_label i.2 (h _) _) ((L j.1).on_label j.2 (h _) _))

include h ne in
theorem sample_product {c : ℂ} (u : Ready (c • localKet L f a)) (hf : FlatSlots (localKet L f a))
    (hn : ¬ u.Bond i j) :
    Represents (sample L f i j a) (Z (source L i a) (source L j a)ᵀ) := by
  have hc : c ≠ 0 := fun e => ready_live u (by rw [e,zero_smul])
  obtain ⟨b,hb,he⟩ := (hf.scaled hc).product u ne hn
  refine sample_scale L f i j a h ne hc hb he ?_
  have hp := (L i.1).position_iso i.2 (a i.1)
  have ht := (L j.1).position_iso j.2 (a j.1)
  exact Represents.step (erase_step hp ht) (space_positive _) (product_formula _ ht
    ((L i.1).on_label i.2 (h _) _) ((L j.1).on_label j.2 (h _) _))

end Slot.Array

end Holant.Pauli

