import Holant.ClassicalHistoryControl

/-!
# Conditional slice Gram matrices and the adjoining label test

Both the support inverse and the matrix quotient are taken on a single
controlled entry. The resulting equality is still represented by a
family on the original history register.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace History

open Conditional

variable {C D X Y Z : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype X] [Fintype Y] [Fintype Z]
  {P : Placement C D X} {Q : Placement C D Y} {T : Placement C D Z}
  {h : History S} {M N : Op X} {R : Op Y}

open MatchedSpace Mixing Register

variable [DecidableEq X] [DecidableEq Y] [DecidableEq D] [Nonempty D]

theorem Has.coupled (hm : h.Has P M) (H : Physical S) (he : Mᴴ = M) :
    h.Has (Physical.matrices P) (paired M M) := by
  rw [paired,he,← reverse_pair]
  exact (hm.pair H hm).reverse

theorem Has.gram {B : Op (X × Y)} (hg : h.Has (P.pair Q) B) (H : Physical S)
    (hb : B.IsHermitian) :
    h.Has (Physical.matrices P) (network B * (network B)ᴴ) := by
  have he := wire_overlap hb (Matrix.conjTranspose_one (n := Y) (α := ℂ))
  simp only [paired,Matrix.conjTranspose_one,Matrix.transpose_one,Matrix.one_kronecker_one,
    Matrix.one_mul,Matrix.mul_one] at he
  rw [he,undo_shuffle,← clasp_eq]
  have ho : (P.pair P.dual).Allows S 1 := Placement.allows_one H.identity H.ports
  exact ((hg.clasp H hg).mul (h.constant H ho.turn)).reverse

def filtered (R : Op (X × Y)) (B : Op X) :=
  expand (paired B B) (network R * (network R)ᴴ)

omit [DecidableEq X] [DecidableEq Y] in
theorem positivity (R : Op (X × Y)) (B : Op X) : (filtered R B).PosSemidef :=
  expand_pos _ (Matrix.posSemidef_self_mul_conjTranspose _)

theorem Has.filtered {B : Op (X × Y)} (hg : h.Has (P.pair Q) B) (H : Physical S)
    (hb : B.IsHermitian) (hm : h.Has P M) (he : Mᴴ = M) :
    h.Has (Physical.matrices P) (History.filtered B M) := by
  have hu := hm.coupled H he
  exact (hu.mul (hg.gram H hb)).mul (hu.adjoint H)

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {U : Matrix X A ℂ} {V : Matrix Y B ℂ}

theorem Has.blocks {L : Op (A × B)} (hg : h.Has (P.pair Q) (expand (U ⊗ₖ V) L))
    (H : Physical S) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (hp : L.PosSemidef) (hn : L ≠ 0) :
    ∃ (c : ℂ) (W : Blocks A B), c ≠ 0 ∧ W.rho = c • L ∧
      h.Has (P.pair P) (expand (U ⊗ₖ U) (control (block W) (block W))) := by
  have hi : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,hu,hv,Matrix.one_kronecker_one]
  have hl : expand (U ⊗ₖ V) L ≠ 0 := by
    intro hz
    apply hn
    rw [← expand_pull hi L,hz,Channel.expand,Matrix.mul_zero,Matrix.zero_mul]
  obtain ⟨c,hc,M,hm⟩ := hg.pass H (expand_pos _ hp) hl
  have hh := hg.smul c
  rw [← hm] at hh
  rw [← expand_scalar] at hm
  obtain ⟨W,hw,he⟩ := Inside.restricted M hu hv hm
  refine ⟨c,W,hc,hw,?_⟩
  rw [he]
  exact Has.copy M hh H

end History

end Holant.Pauli

