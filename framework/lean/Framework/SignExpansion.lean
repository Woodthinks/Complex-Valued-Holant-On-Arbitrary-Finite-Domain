import Framework.SignMatching

/-! Expanding the two signs commutes with summing the data states. Every proper coloring contributes exactly the original partition value. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.SignLayer
open Letters Structure

variable {I V E D R Q : Type} {r : I → ℕ} (G : Wiring r V E Empty)
variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable [Fintype D] [Fintype R] [Fintype Q] [DecidableEq D] [DecidableEq R]
variable (e : Index D R ≃ Q) (f : (i : I) → Tensor D (r i))

def dataWeight (x : Choice G (I := D)) := ∏ i, f (G.label i) (x i)

theorem expansion :
    G.eval (fun i => lift e (f i)) Empty.elim=
      ∑ s, ∑ x, dataWeight G f x*valid G e s x := by
  have h (i : I) (y : Fin (r i) → Q) :
      lift e (f i) y=∑ s : Bool, ∑ x, f i x*(basis e).word (code R s x) y := by
    simp only [lift,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  unfold Wiring.eval Wiring.term
  simp only [h,Fintype.prod_sum,Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum]
  apply congrArg (dataWeight G f x * ·)
  refine ((basis e).grouped G (stamped G R s x) Empty.elim).trans ?_
  simp only [Letters.word,Fintype.prod_empty,mul_one]
  rfl

theorem contribution (s : V → Bool) [Decidable (Coloring G s)] :
    (∑ x, dataWeight G f x * valid G e s x) =
      if Coloring G s then G.eval f Empty.elim else 0 := by
  split
  next h =>
    symm
    apply Fintype.sum_of_injective (assign G) (assignment_injective G)
    · intro x hx
      have z : valid G e s x=0 := by
        by_contra k
        exact hx ((valid_iff G e s x).mp k).2
      rw [z,mul_zero]
    intro w
    rw [value_one G e _ h,mul_one];rfl
  next h =>
    apply Finset.sum_eq_zero
    intro x _
    have z : valid G e s x=0 := by
      by_contra k
      exact h ((valid_iff G e s x).mp k).1
    rw [z,mul_zero]

def multiplicity : ℕ := Nat.card {s // Coloring G s}

theorem evaluate :
    G.eval (fun i => lift e (f i)) Empty.elim=
      (multiplicity G : ℂ) * G.eval f Empty.elim := by
  classical
  rw [expansion]
  simp only [contribution G e f,multiplicity,Nat.card_eq_fintype_card,Fintype.card_subtype,
    ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

end Holant.Framework.SignLayer
