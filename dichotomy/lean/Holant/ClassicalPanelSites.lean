import Holant.ClassicalPanel

/-!
# Finest labels of a balanced product

The endpoint order on each physical edge is chosen once. The receiving
incidence uses precisely the dual frame and the same numerical labels.
A choice at every incidence is still independent before contraction.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Sites

open Conditional

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {A : Bundle C} {S : Set (Gate A D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  (N : Sites S I B)

def active (p : Σ v, I v) : Op (B p) := N.inclusion p * (N.inclusion p)ᴴ

theorem active_ne (p : Σ v, I v) : N.active p ≠ 0 := by
  have he : (N.inclusion p)ᴴ * N.active p * N.inclusion p = 1 := by
    have hi : (N.inclusion p)ᴴ * N.inclusion p = 1 := (N.oriented p).iso
    rw [active,← Matrix.mul_assoc,hi,Matrix.one_mul,hi]
  intro hz
  rw [hz,Matrix.mul_zero,Matrix.zero_mul] at he
  exact zero_ne_one he

theorem supports_rho (p : Σ v, I v) : SupportOf (N.rho p) (N.active p) := by
  classical
  have he := N.lifted p
  have hr : (N.rho p).PosSemidef := (Change.reduced_psd (N.ket p.1) (Change.Bundle.one (Local I B p.1) p.2))
  have hi : (N.inclusion p)ᴴ * N.inclusion p = 1 := (N.oriented p).iso
  have ht : powerAt (R := N.rho p) hr 0 = N.active p := by
    refine (powerAt_expand hr (N.full p).posSemidef hi he.symm 0).trans ?_
    rw [powerAt_zero (N.full p),Channel.expand,Matrix.mul_one]
    rfl
  rw [← ht]
  exact powerAt_support hr

structure Labels (p : Σ v, I v) where
  K : Op (B p)
  fixed : K = N.active p
  reg : Coordinates S (N.position p) K

def labelsAt (p : Σ v, I v) : N.Labels p :=
  ⟨N.active p,rfl,Classical.choice (coordinates (N.supports_rho p).hermitian
    (by
      have hi : (N.inclusion p)ᴴ * N.inclusion p = 1 := (N.oriented p).iso
      rw [active,Matrix.mul_assoc,← Matrix.mul_assoc (N.inclusion p)ᴴ,hi,Matrix.one_mul])
    (N.active_ne p) (N.oriented p).gate)⟩

def Labels.reverse {N : Sites S I B} {t : N.Sources} (R : N.Labels t.val) :
    N.Labels (N.σ t.val) where
  K := mirror (N.e t.val) R.K
  fixed := by
    rw [R.fixed]
    change mirror _ _ = (N.oriented (N.σ t.val)).inc * (N.oriented (N.σ t.val)).incᴴ
    rw [N.oriented_dual]
    exact (reverse_proj (N.e t.val) (N.inclusion t.val)).symm
  reg := R.reg.dual (N.dual t.val)

def sideLabels : ∀ t, N.Labels (N.sides t)
  | .inl s => N.labelsAt s.val
  | .inr s => (N.labelsAt s.val).reverse (t := s)

def labels : ∀ p, N.Labels p := Equiv.piCongrLeft N.Labels N.sides N.sideLabels

theorem labels_side (t : N.Sources ⊕ N.Sources) :
    N.labels (N.sides t) = N.sideLabels t :=
  congrFun ((Equiv.piCongrLeft N.Labels N.sides).symm_apply_apply N.sideLabels) t

theorem labels_dual (t : N.Sources) :
    N.labels (N.σ t.val) = (N.labels t.val).reverse (t := t) := by
  have hl : N.labels t.val = N.labelsAt t.val := N.labels_side (.inl t)
  rw [hl]
  exact N.labels_side (.inr t)

end Sites

end Holant.Pauli

