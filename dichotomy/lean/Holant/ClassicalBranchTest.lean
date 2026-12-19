import Holant.ClassicalIntrinsic

/-!
# Matchedness on each projected local vector

Two copies of the label wire test any chosen branch without requiring
its projection as an individual physical gate. An isometric restriction
then puts the test in the selected coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Center

open Conditional MatchedSpace Change Assembly

variable {X Y Z L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L]
  [DecidableEq Z] [DecidableEq L]

theorem pass_restrict {U : Matrix X Z ℂ} {V : Matrix Y L ℂ} {R : Op (Z × L)}
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (hr : R.PosSemidef) (ht : trace R = 1)
    (test : Reader.Pass (expand (U ⊗ₖ V) R)) : Matched R := by
  have hi : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,hu,hv,Matrix.one_kronecker_one]
  have ht' := (expand_trace hi R).trans ht
  have hl : expand (U ⊗ₖ V) R ≠ 0 := by
    intro hz
    rw [hz,Matrix.trace_zero] at ht'
    exact zero_ne_one ht'
  obtain ⟨c,_,W,hw⟩ := test (expand_pos _ hr) hl
  have hc := congrArg trace hw
  rw [W.rho_trace,Matrix.trace_smul,ht',smul_eq_mul,mul_one] at hc
  rw [← hc,one_smul] at hw
  obtain ⟨M,he,_⟩ := Inside.restricted W hu hv hw
  exact ⟨M,he⟩

variable {I : Type} [Fintype I] [DecidableEq I] {B J K : I → Type}
  [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)]
  [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (K i)]
  {E : ∀ i, J i → Op (B i)} {f : Config B → ℂ} {s : Finset I} {t : I}
  {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} {P : ∀ i, Placement C D (B i)}
  {W : ∀ i, Op (B i)}

theorem branch_test (H : Physical S) (hf : Available P S f)
    (h : ∀ i, Finest S (P i) (W i) (E i)) (ht : t ∉ s)
    (a : Config J) (U : ∀ i, Matrix (B i) (K i) ℂ)
    (hi : ∀ i, (U i)ᴴ * U i = 1) (hp : ∀ i, U i * (U i)ᴴ = E i (a i))
    (hn : NormOne ((kron U)ᴴ *ᵥ f)) (N : Change.Bundle K s Y) :
    Matched (reduced ((kron U)ᴴ *ᵥ f) (N.add t ht)) := by
  classical
  let L : Layout P ((Change.Bundle.view B s).add t ht) ((P t).pair (space P s)) :=
    (single P t).pair (view P s) (by simpa using ht) (by simp)
  have he (j : I) := (h j).1.sectors
  have hg (j : I) := (h j).1.gate
  have hv := (projected H he hg hf).marginal L
  have test := Conditional.selected H (family_sectors he) (copied_family H hg) hv a
  obtain ⟨A,ha⟩ := Along.ordered U hi N
  have q : Along U ((Change.Bundle.view B s).add t ht) (N.add t ht) (U t ⊗ₖ A) :=
    (Along.single U hi t).pair ha (by simpa using ht) (by simp)
  rw [onto_branch E f a U hp,q.reduce hi] at test
  exact pass_restrict (hi t) ha.iso (reduced_psd _ _) (reduced_trace _ _ hn) test

end Center

end Holant.Pauli

