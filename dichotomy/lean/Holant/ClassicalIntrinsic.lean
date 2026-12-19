import Holant.ClassicalPulled

/-!
# Coordinates on actual local components

All local vectors with the same selected label give the same
intrinsic slice space at a fixed cut, including when the other
indices are grouped or reordered.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Center

open Conditional MatchedSpace Change Assembly

variable {I : Type} [Fintype I] [DecidableEq I] {B J K : I → Type}
  [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)]
  [∀ i, DecidableEq (K i)]
  {E : ∀ i, J i → Op (B i)} {f : Config B → ℂ} {s : Finset I} {t : I}
  {C D : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} {P : ∀ i, Placement C D (B i)}
  {ht : t ∉ s}

theorem LocalCut.intrinsic (T : LocalCut P S E f ht) (a : Config J)
    (U : ∀ i, Matrix (B i) (K i) ℂ)
    (hi : ∀ i, (U i)ᴴ * U i = 1) (hp : ∀ i, U i * (U i)ᴴ = E i (a i))
    (hn : (kron U)ᴴ *ᵥ f ≠ 0)
    {Y : Type} [Fintype Y] [DecidableEq Y] (N : Change.Bundle K s Y) :
    slices (reduced ((kron U)ᴴ *ᵥ f) (N.add t ht)) =
      (sector T.M (T.e.symm (a t))).map (liftOp (U t)ᴴ) := by
  have hl : project E f a ≠ 0 := by
    rw [onto_branch E f a U hp]
    intro hz
    have hx := congrArg (fun v => (kron U)ᴴ *ᵥ v) hz
    rw [Matrix.mulVec_mulVec,kron_iso U hi,Matrix.one_mulVec,Matrix.mulVec_zero] at hx
    exact hn hx
  obtain ⟨A,ha⟩ := Along.ordered U hi N
  have q : Along U ((Change.Bundle.view B s).add t ht) (N.add t ht) (U t ⊗ₖ A) :=
    (Along.single U hi t).pair ha (by simpa using ht) (by simp)
  rw [← T.phase a hl,cuts,onto_branch E f a U hp,q.reduce hi,
    pull_slices (hi t) ha.iso (reduced_psd _ _)]

end Center

end Holant.Pauli

