import Holant.ChannelFlagAlignment
import Mathlib.Data.Matrix.Block

/-!
# Block matrices and adapted bases

A family of labels partitions the physical coordinates. Empty fibers
are permitted. A change of basis that preserves the labels is equivalent
to an independent change of basis on each nonempty fiber.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Fiber

open Module Finset Matrix
open scoped Classical

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]


section Lift

variable {J A : Type} [Fintype J] [DecidableEq J] [AddCommGroup A] [Module K A]
  (b c : Basis J K A)

def transition : (Matrix J J K)ˣ :=
  ⟨c.toMatrix b,b.toMatrix c,c.toMatrix_mul_toMatrix_flip b,b.toMatrix_mul_toMatrix_flip c⟩

def entry (g : (Matrix J J K)ˣ) (a : Bool) (i j : J) := if a then g.inv j i else g.val i j

theorem entry_transition (a : Bool) (i j : J) :
    entry (transition b c) a i j = change a b c i j := rfl

theorem transition_surj (g : (Matrix J J K)ˣ) : ∃ c, transition b c = g := by
  let R := Matrix.toLinAlgEquiv b
  let f : A ≃ₗ[K] A := LinearEquiv.ofLinearMap (R g.inv) (R g.val)
    (show (R g.inv) * (R g.val) = 1 by rw [← map_mul,g.inv_val,map_one])
    (show (R g.val) * (R g.inv) = 1 by rw [← map_mul,g.val_inv,map_one])
  refine ⟨b.map f,Units.ext ?_⟩
  change (b.map f).toMatrix b = _
  rw [Basis.toMatrix_map]
  change b.toMatrix ((R g.val) ∘ b) = g.val
  rw [← LinearMap.toMatrix_eq_basisToMatrix]
  exact LinearMap.toMatrixAlgEquiv_toLinAlgEquiv b g.val

end Lift

variable (p : D → D)

abbrev Space (K : Type) (p : D → D) (b : D) := {i // p i = b} → K

abbrev Slot (K : Type) [Field K] (p : D → D) (b : D) := Index K (Space K p b)

variable (K) in
def rankIndex (b : D) : {i // p i = b} ≃ Slot K p b :=
  Fintype.equivFinOfCardEq (Module.finrank_pi K).symm

variable (K) in
def standard (b : D) : Basis (Slot K p b) K (Space K p b) :=
  (Pi.basisFun K _).reindex (rankIndex K p b)

variable (K) in
def number : D ≃ Σ b : D, Slot K p b :=
  (Equiv.sigmaFiberEquiv p).symm.trans (Equiv.sigmaCongrRight (rankIndex K p))

variable (K) in
def coord (b : D) (i : Slot K p b) : D := (number K p).symm ⟨b,i⟩

variable (K) in
theorem label (b : D) (i : Slot K p b) : p (coord K p b i) = b :=
  ((rankIndex K p b).symm i).property

variable (K) in
theorem cover (i : D) : ∃ j, coord K p (p i) j = i :=
  ⟨(rankIndex K p (p i)) ⟨i,rfl⟩,by
    change ((rankIndex K p (p i)).symm ((rankIndex K p (p i)) ⟨i,rfl⟩)).val = i
    rw [Equiv.symm_apply_apply]⟩

variable (K) in
theorem inj (b : D) : Function.Injective (coord K p b) := by
  intro i j h
  exact Sigma.mk.inj_iff.mp ((number K p).symm.injective h) |>.2 |> eq_of_heq


end Fiber

end Holant.Channel.Filtration