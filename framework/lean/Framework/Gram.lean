import Framework.Lift

/-! The observable trace dimension. The two state sets may differ. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Framework.Visible
open Matrix

variable {α : Type*} {ι κ : Type} [Fintype ι] [Fintype κ]
variable (X : α → Matrix ι ι ℂ) (Y : α → Matrix κ κ ℂ)

abbrev space := Submodule.span ℂ (Set.range X)

def combine (c : α →₀ ℂ) := ∑ i ∈ c.support, c i • X i

def GramSolution (c : α →₀ ℂ) : Prop :=
  ∀ j, (∑ i ∈ c.support, c i * trace (X i * X j)) = trace (X j)

omit [Fintype ι] in
theorem combine_mem (c : α →₀ ℂ) : combine X c ∈ space X :=
  Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c,rfl⟩

theorem trace_combine (c : α →₀ ℂ) :
    trace (combine X c) = ∑ i ∈ c.support, c i * trace (X i) := by
  simp only [combine, trace_sum, trace_smul, smul_eq_mul]

theorem gram_iff (c : α →₀ ℂ) :
    GramSolution X c ↔ Represents (space X) (combine X c) := by
  constructor
  · intro hc
    refine ⟨combine_mem X c, ?_⟩
    intro a ha
    induction ha using Submodule.span_induction with
    | mem M hm =>
      obtain ⟨i,rfl⟩ := hm
      simpa only [combine, Matrix.sum_mul, trace_sum, Matrix.smul_mul,
        trace_smul, smul_eq_mul] using hc i
    | zero => rw [mul_zero]
    | add M N _ _ hM hN => rw [mul_add, trace_add, hM, hN, trace_add]
    | smul a M _ hM => rw [Matrix.mul_smul, trace_smul, hM, trace_smul]
  · intro h j
    have e := h.pair (X j) (Submodule.subset_span (Set.mem_range_self j))
    simpa only [combine, Matrix.sum_mul, trace_sum, Matrix.smul_mul,
      trace_smul, smul_eq_mul] using e

structure SameData : Prop where
  one : ∀ i, trace (X i) = trace (Y i)
  two : ∀ i j, trace (X i * X j) = trace (Y i * Y j)

theorem transport (eq : SameData X Y) {E : Matrix ι ι ℂ}
    (he : Represents (space X) E) :
    ∃ F, Represents (space Y) F ∧ trace E = trace F := by
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp he.mem
  change combine X c = E at hc
  subst E
  have sol := (gram_iff X c).mpr he
  refine ⟨combine Y c, (gram_iff Y c).mp ?_, ?_⟩
  · intro j
    simp only [← eq.two, ← eq.one]
    exact sol j
  · simp only [trace_combine, eq.one]

variable [DecidableEq ι] [DecidableEq κ]

theorem gram_solution (m : ClosedMul (space X)) :
    ∃ c : α →₀ ℂ, GramSolution X c := by
  obtain ⟨E, he⟩ := exists_representative m
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp he.mem
  exact ⟨c,(gram_iff X c).mpr (by rwa [show combine X c = E from hc])⟩

/-- All solutions of the linear system return the same nonnegative
integer. The system may use any generating family, including all words. -/
theorem gram_dimension (m : ClosedMul (space X)) :
    ∃ d : ℕ, d ≤ Fintype.card ι ∧ ∀ c, GramSolution X c →
      (∑ i ∈ c.support, c i * trace (X i)) = (d : ℂ) := by
  obtain ⟨E, he⟩ := exists_representative m
  obtain ⟨d,b,t⟩ := he.dimension m
  refine ⟨d,b,fun c hc => ?_⟩
  rw [← trace_combine, ((gram_iff X c).mp hc).unique_trace he, t]

/-- The lower bound in trace induction. Every model with the same
closed one- and two-point tests must have room for this projector. -/
theorem dimension_bound (m : ClosedMul (space Y)) (eq : SameData X Y)
    {P : Matrix ι ι ℂ} (hp : Represents (space X) P) (hi : P*P=P) :
    P.rank ≤ Fintype.card κ := by
  obtain ⟨F,hf,ht⟩ := transport X Y eq hp
  obtain ⟨d,hd,he⟩ := hf.dimension m
  rw [Oracle.Chart.idempotent_trace _ hi, he, Nat.cast_inj] at ht
  exact ht.symm ▸ hd

theorem rank_invariant (eq : SameData X Y)
    {P : Matrix ι ι ℂ} {Q : Matrix κ κ ℂ}
    (hp : Represents (space X) P) (hi : P*P=P)
    (hq : Represents (space Y) Q) (hj : Q*Q=Q) : P.rank = Q.rank := by
  obtain ⟨F,hf,ht⟩ := transport X Y eq hp
  rw [hf.unique_trace hq, Oracle.Chart.idempotent_trace _ hi,
    Oracle.Chart.idempotent_trace _ hj, Nat.cast_inj] at ht
  exact ht

end Holant.Framework.Visible
