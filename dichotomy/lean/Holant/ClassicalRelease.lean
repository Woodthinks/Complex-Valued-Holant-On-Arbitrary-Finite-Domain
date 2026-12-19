import Holant.ClassicalConditional

/-!
# Isolating one conditional contraction

A matched realization of a controlled direct sum restricts to a matched
realization of each normalized nonzero block. This result does not bound
the number of admissible simultaneous control values.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker

namespace Conditional

variable {A B X Y I K L : Type}

def flip (R : Op (X × Y)) : Op (Y × X) :=
  Rᵀ.submatrix (Equiv.prodComm Y X) (Equiv.prodComm Y X)

theorem flip_choi [Fintype K] (V : K → Matrix X Y ℂ) :
    flip (choi V) = choi (adj V) := by
  ext ⟨y,x⟩ ⟨t,z⟩
  change (∑ k, V k z t * star (V k x y)) = ∑ k, star (V k x y) * star (star (V k z t))
  exact Finset.sum_congr rfl fun k _ => by rw [star_star,mul_comm]

variable [Fintype I] {E : I → Op A} {F : I → Op B} {R : I → Op (X × Y)}

theorem flip_direct :
    flip (direct E F R) =
      direct (fun i => (F i)ᵀ) (fun i => (E i)ᵀ) (fun i => flip (R i)) := by
  ext ⟨⟨b,y⟩,⟨a,x⟩⟩ ⟨⟨t,z⟩,⟨r,w⟩⟩
  change (∑ i, splice (E i) (F i) (R i)) ((r,w),(t,z)) ((a,x),(b,y)) = _
  rw [Matrix.sum_apply,direct,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change E i r a * F i t b * R i (w,z) (x,y) = F i t b * E i r a * R i (w,z) (x,y)
  rw [mul_comm (E i r a)]

variable [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
  [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y]
  [Fintype K] [Fintype L]
  {V : K → Matrix (A × X) (B × Y) ℂ} {W : L → Matrix X Y ℂ}

theorem round (hE : Sectors E) (hF : Sectors F) (hv : choi V = direct E F R)
    (i : I) {r : ℝ} (hr : 0 < r) (hi : R i = (r : ℂ) • choi W) (D : Op X) :
    ambientS V (E i ⊗ₖ D) = E i ⊗ₖ ambientS W D := by
  have ha := congrArg flip hv
  rw [flip_choi,flip_direct] at ha
  have hb : flip (R i) = (r : ℂ) • choi (adj W) := by rw [hi,← flip_choi]; rfl
  have hx := indexed hF.dual hE.dual ha i hr hb D
  rw [Matrix.transpose_transpose] at hx
  rw [ambientS,hx,indexed hE hF hv i hr hi,ambientS]

theorem kron_cancel {A X : Type} {P : Op A} {M N : Op X}
    (hp : P ≠ 0) (h : P ⊗ₖ M = P ⊗ₖ N) : M = N := by
  by_cases hn : ∃ i j, P i j ≠ 0
  · obtain ⟨i,j,hij⟩ := hn
    ext x y
    apply mul_left_cancel₀ hij
    exact congrArg (fun T : Op (A × X) => T (i,x) (j,y)) h
  exfalso
  apply hp
  push Not at hn
  exact Matrix.ext hn

theorem release (hE : Sectors E) (hF : Sectors F) (hm : Matched (direct E F R))
    (i : I) {r : ℝ} (hr : 0 < r) {T : Op (X × Y)}
    (ht : trace T = 1) (hp : T.PosSemidef) (hi : R i = (r : ℂ) • T) : Matched T := by
  obtain ⟨W,rfl⟩ := exists_choi hp
  obtain ⟨M,hm⟩ := hm
  have hh := (criterion M.kraus M.rho_trace).mp ⟨M,rfl⟩
  apply (criterion W ht).mpr
  intro D
  have h := hh (E i ⊗ₖ D)
  rw [round hE hF hm i hr hi,round hE hF hm i hr hi] at h
  exact kron_cancel (hE.live i) h

end Conditional

end Holant.Pauli

