import Framework.Tests

/-! Minimal dimension for branching tests closed under edge insertion. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Holant.Framework.Visible
open Matrix Bond
variable {I A : Type} {r : I → ℕ} {T : Tests r A} {D L : Type}
  [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L]
  {f : (i : I) → (Fin (r i) → D) → ℂ} {U : Matrix D L ℂ}

private theorem mem_right {J : Submodule ℂ (Matrix D D ℂ)} {x y : Matrix D D ℂ}
    (hx : x ∈ J) (h : x-y ∈ radical J) : y ∈ J := by
  have w := J.sub_mem hx h.1
  rwa [sub_sub_cancel] at w

private theorem cut_lift (hp : Represents (ideal f T) (U*Uᵀ)) (a : A)
    (e : Fin (T.edges a)) (M : Fin (T.edges a) → Matrix D D ℂ)
    (N : Fin (T.edges a) → Matrix L L ℂ)
    (hm : ∀ i, Matches (ideal f T) (M i) (U*N i*Uᵀ)) :
    cut (weight (T.net a) f) M e -
      U*cut (weight (T.net a) (change f U)) N e*Uᵀ ∈ radical (ideal f T) := by
  have s := ideal_stable f (T := T) a
  have hb := s _ (fun i => (hm i).right) e
  have hc := (radical _).sub_mem (cut_congr s hm e) (hp.sandwich (ideal_mul f) hb)
  rw [sub_sub_sub_cancel_right] at hc
  rw [pull_cut]
  simpa only [Matrix.mul_assoc] using hc

/-- All nested tests commute with compression modulo the trace radical.
The induction includes linear combinations and repeated visits to a vertex. -/
theorem Term.compression (hp : Represents (ideal f T) (U*Uᵀ))
    (hu : Uᵀ*U=1) (w : Term T) :
    w.read f - U*w.read (change f U)*Uᵀ ∈ radical (ideal f T) := by
  induction w with
  | zero => simp [Term.read]
  | add u v h k =>
    rw [Term.read, Term.read,Matrix.mul_add,Matrix.add_mul,add_sub_add_comm]
    exact (radical _).add_mem h k
  | scale z u h =>
    rw [Term.read, Term.read,Matrix.mul_smul,Matrix.smul_mul,← smul_sub]
    exact (radical _).smul_mem z h
  | turn u h =>
    have q := radical_transpose (ideal_transpose f) h
    rw [Term.read,Term.read]
    simpa only [transpose_sub,transpose_mul,transpose_transpose,Matrix.mul_assoc] using q
  | chain u v h k =>
    have a := radical_mul_right (ideal_mul f) h (v.mem f)
    have b := radical_mul_left (ideal_mul f) (mem_right (u.mem f) h) k
    rw [sub_mul] at a
    rw [mul_sub] at b
    have z := (radical _).add_mem a b
    rw [sub_add_sub_cancel, Matrix.mul_assoc _ Uᵀ, ← Matrix.mul_assoc Uᵀ,
      ← Matrix.mul_assoc Uᵀ, hu, one_mul] at z
    rw [Term.read,Term.read]
    simpa only [Matrix.mul_assoc] using z
  | openAt a e used child ih =>
    rw [Term.read,Term.read]
    apply cut_lift hp
    intro i
    split
    · exact Matches.of_radical ((child i).mem f) (mem_right ((child i).mem f) (ih i)) (ih i)
    · rw [Matrix.mul_one]
      exact Matches.wire hp

theorem compression_equivalent (hp : Represents (ideal f T) (U*Uᵀ))
    (hu : Uᵀ*U=1) : Equivalent f T (change f U) := by
  intro w
  have h := trace_eq_of_equiv (ideal_mul f) (w.compression hp hu)
  rwa [trace_mul_cycle,hu,one_mul] at h

/-- The trace of any Gram solution is the least state count among all
models agreeing on this grammar. Witness the upper bound by a common
rectangular change at every port, and the lower bound by double traces. -/
theorem minimum (f : (i : I) → (Fin (r i) → D) → ℂ) (T : Tests r A) :
    ∃ (n : ℕ) (U : Matrix D (Fin n) ℂ), n ≤ Fintype.card D ∧ Uᵀ*U=1 ∧
      Equivalent f T (change f U) ∧
      (∀ E, Represents (ideal f T) E → trace E = (n : ℂ)) ∧
      ∀ {K : Type} [Fintype K] [DecidableEq K] (g : (i : I) → (Fin (r i) → K) → ℂ),
        Equivalent f T g → n ≤ Fintype.card K := by
  obtain ⟨P,hp,hi,ht⟩ := projector (ideal_mul (T := T) f) (ideal_transpose f)
  obtain ⟨U,hU,hu⟩ := orthogonal_factor hi ht
  refine ⟨P.rank,U,P.rank_le_card_width,hu,compression_equivalent (by rwa [hU]) hu,
    fun E hE => (hE.unique_trace hp).trans (Oracle.Chart.idempotent_trace P hi),?_⟩
  intro K _ _ g h
  have mg := ideal_mul (T := T) g
  rw [ideal_eq_span] at hp mg
  exact dimension_bound _ _ mg h.gram hp hi

end Holant.Framework.Visible
