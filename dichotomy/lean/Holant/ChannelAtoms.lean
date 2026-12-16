import Holant.ChannelProjectors

/-!
# Orthogonal primitive projections adapted to a Hermitian element

A nonscalar corner splits into strictly smaller projections. Splitting first
with the specified element ensures that all final projections commute with it.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


namespace Corners

variable [DecidableEq X] {A : SA X} {P Q H D : Op X}

theorem scalar_of_hermitian (_hp : Projection A P)
    (hm : ∀ H : Op X, H ∈ A → H.IsHermitian → ∃ c : ℂ, P * H * P = c • P)
    {B : Op X} (hb : B ∈ A) : ∃ c : ℂ, P * B * P = c • P := by
  have hs : Bᴴ ∈ A := star_mem hb
  have h1 : (B + Bᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  have h2 : (Complex.I • (B - Bᴴ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg,
      neg_sub]
  obtain ⟨c,hc⟩ := hm _ (A.add_mem hb hs) h1
  obtain ⟨d,hd⟩ := hm _ (A.smul_mem (A.sub_mem hb hs) _) h2
  rw [Matrix.mul_add, Matrix.add_mul] at hc
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul] at hd
  have hd' : (P * B * P - P * Bᴴ * P) = (-Complex.I * d) • P := by
    rw [mul_smul, ← hd, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  refine ⟨(2 : ℂ)⁻¹ * (c + -Complex.I * d), ?_⟩
  rw [mul_smul, add_smul, ← hc, ← hd', add_add_sub_cancel, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]

theorem split_commuting (hp : Projection A P) (hn : P ≠ 0) (hD : D ∈ A)
    (hh : D.IsHermitian) (hcomm : D * P = P * D) (hnat : ¬Atom A P) :
    ∃ Q, Projection A Q ∧ Q ≠ 0 ∧ Q ≠ P ∧ P * Q = Q ∧ D * Q = Q * D := by
  have hsub (B : Op X) (hb : B ∈ A) (hs : B.IsHermitian) (hn : ¬∃ c : ℂ, P * B * P = c • P) :
      ∃ Q, Projection A Q ∧ Q ≠ 0 ∧ Q ≠ P ∧ P * Q = Q ∧
        (P * B * P) * Q = Q * (P * B * P) := by
    apply split_hermitian hp (A.mul_mem (A.mul_mem hp.mem hb) hp.mem) _ _ hn
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hp.herm,
        hs.eq, ← Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hp.idem]
  have hDP : P * D * P = D * P := by rw [← hcomm, Matrix.mul_assoc, hp.idem]
  have lift_comm (Q : Op X) (hq : Projection A Q) (hpq : P * Q = Q)
      (h : P * D * P * Q = Q * (P * D * P)) : D * Q = Q * D := by
    rw [hDP, Matrix.mul_assoc, hpq, hcomm, ← Matrix.mul_assoc, hp.right_eq hq hpq] at h
    exact h
  by_cases hc : ∃ c : ℂ, P * D * P = c • P
  · obtain ⟨c,hc⟩ := hc
    have hbad : ¬∀ H : Op X, H ∈ A → H.IsHermitian → ∃ c : ℂ, P * H * P = c • P :=
      fun h => hnat ⟨hp, hn, scalar_of_hermitian hp h⟩
    push Not at hbad
    obtain ⟨B,hb,hs,hn⟩ := hbad
    obtain ⟨Q,hq,hqn,hne,hpq,_⟩ := hsub B hb hs (not_exists.mpr hn)
    refine ⟨Q,hq,hqn,hne,hpq,lift_comm Q hq hpq ?_⟩
    rw [hc, Matrix.smul_mul, Matrix.mul_smul, hpq, hp.right_eq hq hpq]
  · obtain ⟨Q,hq,hqn,hne,hpq,h⟩ := hsub D hD hh hc
    exact ⟨Q,hq,hqn,hne,hpq,lift_comm Q hq hpq h⟩

/-- A finite decomposition within a corner. -/
structure Atomic (A : SA X) (D P : Op X) (s : Finset (Op X)) : Prop where
  atom : ∀ Q ∈ s, Atom A Q
  commutes : ∀ Q ∈ s, D * Q = Q * D
  inside : ∀ Q ∈ s, P * Q = Q
  orth : ∀ Q ∈ s, ∀ R ∈ s, Q ≠ R → Q * R = 0
  total : ∑ Q ∈ s, Q = P

theorem zero_cross {B C : Op X} (hb : Projection A B) (_hc : Projection A C)
    (h : B * C = 0) {s t : Finset (Op X)} (hs : Atomic A D B s) (ht : Atomic A D C t)
    {Q R : Op X} (hq : Q ∈ s) (hr : R ∈ t) : Q * R = 0 := by
  have hq' := hb.right_eq (hs.atom Q hq).toProjection (hs.inside Q hq)
  have hr' := ht.inside R hr
  calc
    Q * R = Q * B * (C * R) := by rw [hq', hr']
    _ = 0 := by rw [← Matrix.mul_assoc, Matrix.mul_assoc Q B C, h, Matrix.mul_zero, Matrix.zero_mul]

theorem combine {B C : Op X} (hb : Projection A B) (hc : Projection A C)
    (h : B * C = 0) {s t : Finset (Op X)} (hs : Atomic A D B s) (ht : Atomic A D C t) :
    ∃ u, Atomic A D (B + C) u := by
  classical
  have h' : C * B = 0 := by
    simpa only [Matrix.conjTranspose_mul,hb.herm,hc.herm,Matrix.conjTranspose_zero] using
      congrArg Matrix.conjTranspose h
  have hd : Disjoint s t := by
    refine Finset.disjoint_left.mpr fun Q hq hr => ?_
    have hz := zero_cross hb hc h hs ht hq hr
    exact (hs.atom Q hq).ne_zero (((hs.atom Q hq).idem).symm.trans hz)
  refine ⟨s ∪ t, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q hq
    exact (Finset.mem_union.mp hq).elim (hs.atom Q) (ht.atom Q)
  · intro Q hq
    exact (Finset.mem_union.mp hq).elim (hs.commutes Q) (ht.commutes Q)
  · intro Q hq
    rw [Matrix.add_mul]
    rcases Finset.mem_union.mp hq with hs' | ht'
    · have hz : C * Q = 0 := by
        rw [← hs.inside Q hs', ← Matrix.mul_assoc, h', Matrix.zero_mul]
      rw [hz, add_zero,hs.inside Q hs']
    · have hz : B * Q = 0 := by
        rw [← ht.inside Q ht', ← Matrix.mul_assoc, h, Matrix.zero_mul]
      rw [hz, zero_add,ht.inside Q ht']
  · intro Q hq R hr hne
    rcases Finset.mem_union.mp hq with hx | hx <;> rcases Finset.mem_union.mp hr with hy | hy
    · exact hs.orth Q hx R hy hne
    · exact zero_cross hb hc h hs ht hx hy
    · exact zero_cross hc hb h' ht hs hx hy
    · exact ht.orth Q hx R hy hne
  · rw [Finset.sum_union hd, hs.total, ht.total]

theorem atomic_decomposition {P : Op X} (hp : Projection A P) (hD : D ∈ A)
    (hh : D.IsHermitian) (hcomm : D * P = P * D) : ∃ s, Atomic A D P s := by
  classical
  by_cases hz : P = 0
  · subst P
    exact ⟨∅, by constructor <;> simp⟩
  by_cases ha : Atom A P
  · refine ⟨{P}, ?_⟩
    constructor <;> simp [ha, hp.idem, hcomm]
  obtain ⟨Q,hq,hqn,hne,hpq,hdq⟩ := split_commuting hp hz hD hh hcomm ha
  have hc := hp.complement hq hpq
  have hcn : P - Q ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hdc : D * (P - Q) = (P - Q) * D := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hcomm, hdq]
  have hr := hp.add_rank hq hpq
  have hqpos := hq.rank_pos hqn
  have hcpos := hc.rank_pos hcn
  obtain ⟨s,hs⟩ := atomic_decomposition hq hD hh hdq
  obtain ⟨t,ht⟩ := atomic_decomposition hc hD hh hdc
  have hcross : Q * (P - Q) = 0 := by
    rw [Matrix.mul_sub,hp.right_eq hq hpq,hq.idem,sub_self]
  simpa only [add_sub_cancel] using combine hq hc hcross hs ht
termination_by P.rank
decreasing_by all_goals omega

theorem full_atomic (hD : D ∈ A) (hh : D.IsHermitian) : ∃ s, Atomic A D 1 s :=
  atomic_decomposition ⟨A.one_mem,Matrix.conjTranspose_one,Matrix.one_mul _⟩ hD hh
    (by rw [Matrix.one_mul,Matrix.mul_one])

end Corners
end Holant.Channel