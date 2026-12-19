import Holant.ChannelFlagShare
import Holant.ChannelFlagKron

/-!
# The same position ray at every local tuple

The operator on one position of an incidence is determined by the
unconditional marginal. The other labels change only the positive
multiplier on this operator. This licenses the same quarter-power
normalization at every occurrence of the position.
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

section Algebra

variable {I X Y : Type} [Fintype I] [DecidableEq I] {T : I → Type}
  [∀ j, Fintype (T j)] [∀ j, Nonempty (T j)] [∀ j, DecidableEq (T j)]

theorem ray_positive [Nonempty X] {U V : Op X} (hu : U.PosDef) (hv : V.PosDef)
    {z : ℂ} (e : U = z • V) : 0 < z := by
  let x := Classical.arbitrary X
  have h : 0 < U x x := hu.diag_pos
  have k : 0 < V x x := hv.diag_pos
  rw [e,Matrix.smul_apply,smul_eq_mul] at h
  simpa only [mul_assoc,mul_inv_cancel₀ k.ne',mul_one] using mul_pos h (inv_pos.mpr k)

omit [∀ j, DecidableEq (T j)] in
theorem slot_trace (M : ∀ i, Op (T i)) (r : I) :
    left ((kron M).submatrix (Slot.separate T r).symm (Slot.separate T r).symm) =
      trace (restMap M r) • M r := by
  have he : (kron M).submatrix (Slot.separate T r).symm (Slot.separate T r).symm =
      M r ⊗ₖ restMap M r := by
    ext x y
    rw [Matrix.submatrix_apply,split_entry M r]
    change (M r ⊗ₖ restMap M r) (Slot.separate T r ((Slot.separate T r).symm x))
      (Slot.separate T r ((Slot.separate T r).symm y)) = _
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rw [he,left_tensor]

end Algebra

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
theorem licensed_axis {M : ∀ i, Op ((L t).T (a t) i)} {z : ℂ}
    (hm : ∀ i, (M i).PosDef)
    (he : ((L t).V (a t))ᴴ * reduced f (Change.Bundle.one B t) * (L t).V (a t) =
      z • Change.kron M) :
    ∃ c : ℂ, 0 < c ∧ reduced (localKet L f a) (Change.Bundle.one (Row L a) ⟨t,i⟩) =
      c • M i := by
  obtain ⟨b,hb,eq⟩ := licensed_scale L a t Hphys hf h hs hr hn
  have e : reduced (groupedKet L f a) (Change.Bundle.one (Grouped L a) t) =
      (b⁻¹ * z) • Change.kron M := by
    rw [mul_smul,← he,eq,inv_smul_smul₀ hb.ne']
  have em : reduced (localKet L f a) (Change.Bundle.one (Row L a) ⟨t,i⟩) =
      (b⁻¹ * z * trace (restMap M i)) • M i := by
    rw [read_slot,e,Matrix.submatrix_smul,Pi.smul_apply,Pi.smul_apply,left_smul,slot_trace,smul_smul]
  exact ⟨_,ray_positive (licensed_slot L a t i Hphys hf h hs hr hn) (hm i) em,em⟩

end Positive
end Holant.Channel.Filtration