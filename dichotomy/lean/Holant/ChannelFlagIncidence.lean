import Holant.ChannelFlagSupported
import Holant.ChannelFlagActiveFactors
import Holant.ChannelFlagAxisRay
import Holant.ChannelFlagPair

/-!
# Incidence powers on the selected grid

A single physical power acts on every local tuple through the same
slot factors. All conclusions are obtained in the original ambient
coordinates, with possible inactive complement.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Positive

open Matrix Finset Holant.Pauli Holant.Cook.Directed
open Holant.Pauli.Conditional
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {E : J → Op X} {D : Op X}

variable {C U : Type} [Fintype C] [DecidableEq C] [Fintype U] [DecidableEq U]
  [Nonempty U] {G : Bundle C} {S : Set (Gate G U)} {P : Placement C U X}

theorem support_intertwines {V : Matrix X Y ℂ} (hd : D.PosSemidef)
    (hi : Vᴴ * V = 1) (hs : powerAt hd 0 * V = V)
    (hc : Commute D (V * Vᴴ)) :
    (Vᴴ * D * V).PosDef ∧ ∀ s, powerAt hd s * V =
      V * powerAt (hd.conjTranspose_mul_mul_same V) s := by
  have e : D * V = V * (Vᴴ * D * V) := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← hc.eq,Matrix.mul_assoc _ _ V,
      Matrix.mul_assoc,hi,Matrix.mul_one]
  have he := powerAt_intertwine hd (hd.conjTranspose_mul_mul_same V) e
  refine ⟨?_,he⟩
  have hp : powerAt (hd.conjTranspose_mul_mul_same V) 0 = 1 := by
    have hh := congrArg (fun A => Vᴴ * A) ((he 0).symm.trans hs)
    rwa [← Matrix.mul_assoc,hi,Matrix.one_mul] at hh
  have hl : powerAt (hd.conjTranspose_mul_mul_same V) (-1) * (Vᴴ * D * V) = 1 := by
    rw [← hp,← neg_add_cancel (1:ℝ),← powerAt_mul,powerAt_one]
  exact (hd.conjTranspose_mul_mul_same V).posDef_iff_isUnit.mpr
    (isUnit_of_mul_isUnit_right (hl.symm ▸ isUnit_one :
      IsUnit (powerAt (hd.conjTranspose_mul_mul_same V) (-1) * (Vᴴ * D * V))))

theorem incidence (L : Slot.Grid E) (H : Pauli.Physical S)
    (hd : D.PosSemidef) (hg : P.Allows S D) (h : Sectors E)
    (he : (P.pair P).Allows S (Register.control E E))
    (hs : SupportOf D (∑ j, E j))
    (hw : ∀ i, (P.pair P).Allows S (L.gate {i})) (j : J) :
    ∃ (z : ℂ) (A : ∀ i, Op (L.T j i)) (ha : ∀ i, (A i).PosDef), 0 < z ∧
      (L.V j)ᴴ * D * L.V j = z • Change.kron A ∧
      ∀ s : ℝ, powerAt hd s * L.V j = L.V j *
        (powerSpecialization s z • Change.kron (fun i => powerAt (ha i).posSemidef s)) := by
  have hv : powerAt hd 0 * L.V j = L.V j := by
    have e : E j * L.V j = L.V j := by
      rw [← L.supp,Matrix.mul_assoc,L.iso,Matrix.mul_one]
    rw [← hs.eq_powerAt hd,← e,← Matrix.mul_assoc,h.sum_fix]
  have hc : Commute D (L.V j * (L.V j)ᴴ) := by
    rw [L.supp]
    exact Supported.commutes H hd hg h he hs j
  obtain ⟨hp,hp'⟩ := support_intertwines hd (L.iso j) hv hc
  obtain ⟨z,A,hz,eq,ha⟩ := supported_factors L H hd hg h hw j hv hp
  refine ⟨z,A,ha,hz,eq,fun s => ?_⟩
  rw [hp',powers _ (fun i => (ha i).posSemidef) eq]

end Positive
end Holant.Channel.Filtration