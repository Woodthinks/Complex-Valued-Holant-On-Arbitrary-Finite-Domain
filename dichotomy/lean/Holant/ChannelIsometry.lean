import Holant.ChannelFixed

/-!
# The isomorphism of the fixed algebras

Commutation with every round-trip Kraus matrix implies intertwining with
each single-step matrix. This yields a star algebra isomorphism. The
weighted pairing then characterizes idempotence as the inclusion of the
entire forward range in the fixed algebra.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]

variable [DecidableEq X] [DecidableEq Y] {V : K → Matrix X Y ℂ}

theorem S_phi (V : K → Matrix X Y ℂ) (B : Op Y) :
    S V (phi V B) = phi V (S (adj V) B) := by
  rw [S_eq, S_eq, adj_adj]

theorem phi_fixed {B : Op Y} (hb : S (adj V) B = B) : S V (phi V B) = phi V B := by
  rw [S_phi, hb]

theorem reverse_fixed {A : Op X} (ha : S V A = A) :
    S (adj V) (phi (adj V) A) = phi (adj V) A := by
  rw [S_phi, adj_adj, ha]

/-- Recover a one-step intertwiner from the two-step commutants. -/
theorem phi_intertwines (h : Supported V) {B : Op Y} (hb : S (adj V) B = B) (k : K) :
    phi V B * normalized V k = normalized V k * B := by
  let P := normalized V
  let Q := normalized (adj V)
  let A := phi V B
  have ha := (fixed_iff h _).mp (phi_fixed hb)
  have he (j : K) : A * (P k * Q j) = P k * Q j * A := ha (k,j)
  have hu : applyK Q 1 = 1 := phi_one h.adjoint
  have hr : applyK Q A = B := by
    rw [S_eq, adj_adj] at hb
    exact hb
  calc
    A * P k = A * P k * applyK Q 1 := by rw [hu, Matrix.mul_one]
    _ = P k * applyK Q A := by
      simp only [applyK, Matrix.mul_one, Matrix.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [← Matrix.mul_assoc, Matrix.mul_assoc A, he]
      simp only [Matrix.mul_assoc]
    _ = P k * B := by rw [hr]

theorem phi_mul_left (h : Supported V) {B : Op Y} (hb : S (adj V) B = B) (C : Op Y) :
    phi V (B * C) = phi V B * phi V C :=
  intertwiner_left (phi_intertwines h hb) C

theorem phi_mul_right (h : Supported V) {B : Op Y} (hb : S (adj V) B = B) (C : Op Y) :
    phi V (C * B) = phi V C * phi V B := by
  have he := congrArg Matrix.conjTranspose (phi_mul_left h (fixed_star hb) Cᴴ)
  simpa only [← phi_star, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using he

set_option maxHeartbeats 1000000 in
def fixedIso (h : Supported V) : fixed h.adjoint ≃⋆ₐ[ℂ] fixed h where
  toFun B := ⟨phi V B, phi_fixed B.property⟩
  invFun A := ⟨phi (adj V) A, reverse_fixed A.property⟩
  left_inv B := by
    apply Subtype.ext
    have hb : S (adj V) B = B := B.property
    rw [S_eq, adj_adj] at hb
    exact hb
  right_inv A := by
    apply Subtype.ext
    have ha : S V A = A := A.property
    rw [S_eq] at ha
    exact ha
  map_mul' B C := Subtype.ext (phi_mul_left h (B := B.val) B.property C.val)
  map_add' B C := Subtype.ext (applyK_add (normalized V) B.val C.val)
  map_star' B := Subtype.ext (phi_star (V := V) B.val)
  map_smul' z B := Subtype.ext (applyK_smul (normalized V) z B.val)

/-- An orthogonal kernel test in the weighted pairing. -/
theorem S_eq_zero_iff (h : Supported V) (A : Op X) :
    S V A = 0 ↔ phi (adj V) A = 0 := by
  constructor
  · intro he
    apply (weighted_eq_zero_iff h.source _).mp
    rw [← weighted_S h, he]
    simp [weighted, gamma]
  · intro he
    rw [S_eq, he]
    exact applyK_zero _

/-- The idempotence condition on the channel in the weighted test. -/
def IsProjection (V : K → Matrix X Y ℂ) : Prop := ∀ A, S V (S V A) = S V A

theorem idempotent_iff_range_fixed (h : Supported V) :
    IsProjection V ↔ ∀ B, S V (phi V B) = phi V B := by
  constructor
  · intro hs B
    let A := phi V B
    have hd : phi (adj V) (S V A - A) = 0 := by
      apply (S_eq_zero_iff h _).mp
      exact (applyK_sub (step V) _ _).trans (sub_eq_zero.mpr (hs A))
    apply sub_eq_zero.mp
    apply (weighted_eq_zero_iff h.target _).mp
    change weighted (sigma V) (S V A - A) (S V A - phi V B) = 0
    rw [weighted_sub_right, weighted_S h, weighted_adjoint h, hd]
    simp [weighted]
  · intro hfix A
    exact (congrArg (S V) (S_eq V A)).trans ((hfix _).trans (S_eq V A).symm)

theorem adjoint_idempotent (h : Supported V) (hs : IsProjection V) :
    IsProjection (adj V) := by
  intro B
  rw [S_eq, S_eq, adj_adj, ← S_eq V, (idempotent_iff_range_fixed h).mp hs]

theorem phi_factors (h : Supported V) (hs : IsProjection V) (B : Op Y) :
    phi V (S (adj V) B) = phi V B :=
  (S_phi V B).symm.trans ((idempotent_iff_range_fixed h).mp hs B)

end Holant.Channel
