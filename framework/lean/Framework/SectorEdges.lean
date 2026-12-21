import Framework.SectorSum

/-! An edge with unmodified identity weight forces its two endpoints to use the same orthogonal summand. Arbitrary operators can be kept on marked edges. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace Holant.Framework.DirectSum
open Incidence Matrix Bond Structure Realification

variable {I V E D T : Type} {r : I → ℕ} (G : Wiring r V E Empty)
variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable [Fintype D] [DecidableEq D] [Fintype T]
variable (f : (i : I) → Tensor D (r i)) (P : T → Matrix D D ℂ)

def entries (s : V → T) (M : E → Matrix D D ℂ) (e : E) :=
  P (s (owner G (e,false)))*M e*(P (s (owner G (e,true))))ᵀ

theorem edge_sum (h : Resolves f P) (M : E → Matrix D D ℂ) :
    value (weight G f) M=∑ s : V → T, value (weight G f) (entries G P s M) := by
  have z := expand G f P h (factor M)
  simp only [Incidence.exchange,tagged,factor,Bool.false_eq_true,ite_false,ite_true,transpose_one,
    Matrix.mul_one] at z
  exact z

structure Orthogonal (P : T → Matrix D D ℂ) : Prop where
  symm (i : T) : (P i)ᵀ=P i
  idempotent (i : T) : P i * P i=P i
  disjoint {i j : T} : i≠j → P i * P j=0

def Together (used : E → Prop) :=
  ∀ s : V → Bool, (∀ e, ¬used e → s (owner G (e,true))=s (owner G (e,false))) →
    ∃ b, ∀ v, s v=b

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype T] in
theorem constant [Nonempty V] {used : E → Prop} (h : Together G used)
    (s : V → T) (k : ∀ e, ¬used e → s (owner G (e,true))=s (owner G (e,false))) :
    ∃ b, ∀ v, s v=b := by
  classical
  let a := Classical.arbitrary V
  obtain ⟨b,t⟩ := h (fun v => decide (s v=s a)) (fun e c => by rw [k e c])
  have y : true=b := by simpa using t a
  exact ⟨s a,fun v => of_decide_eq_true ((t v).trans y.symm)⟩

omit [DecidableEq V] [Fintype T] in
theorem monochrome [Nonempty V] (p : Orthogonal P) {used : E → Prop} (t : Together G used)
    {M : E → Matrix D D ℂ} (m : ∀ e, ¬used e → M e=1)
    (s : V → T) (z : value (weight G f) (entries G P s M)≠0) :
    ∃ b, ∀ v, s v=b := by
  apply constant G t
  intro e a
  by_contra l
  have u : entries G P s M e=0 := by
    rw [entries,m e a,p.symm,Matrix.mul_one,p.disjoint (Ne.symm l)]
  apply z
  apply Finset.sum_eq_zero
  intro w _
  rw [Finset.prod_eq_zero (Finset.mem_univ e) ?_,mul_zero]
  rw [u];rfl

end Holant.Framework.DirectSum
