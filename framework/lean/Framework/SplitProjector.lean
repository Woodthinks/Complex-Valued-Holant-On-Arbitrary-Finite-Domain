import Framework.PureSlots
import Framework.Synchronous

/-! A proper slider yields two nonzero orthogonal projections resolving the original family in its actual coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1170000
noncomputable section
namespace Holant.Framework.Sliding
open Matrix Bond Structure
variable {I D : Type} [Fintype D] [DecidableEq D] {r : I → ℕ}
variable (f : (i : I) → Tensor D (r i))

def part (P : Matrix D D ℂ) (i : Bool) := if i then P else 1-P

variable {f} {P : Matrix D D ℂ} (p : Proper f P)
include p

theorem Proper.complement : Proper f (1-P) where
  toCentre := (unit f).sub p.toCentre
  idempotent := p.idempotent.one_sub
  nonzero := sub_ne_zero.mpr p.not_one.symm
  not_one := by
    intro n
    apply p.nonzero
    exact (sub_eq_self.mp n)

theorem Proper.piece (i : Bool) : Proper f (part P i) := by
  cases i
  · exact p.complement
  exact p

theorem Proper.orthogonal : DirectSum.Orthogonal (part P) where
  symm i := (p.piece i).symm
  idempotent i := (p.piece i).idempotent
  disjoint := by
    intro i j d
    cases i <;> cases j
    · exact (d rfl).elim
    · exact p.idempotent.one_sub_mul_self
    · exact p.idempotent.mul_one_sub_self
    exact (d rfl).elim

theorem Proper.resolves (h : ∀ i, 0 < r i) : DirectSum.Resolves f (part P) := by
  intro i
  rw [Fintype.sum_bool]
  exact split_slots _ p.idempotent (any_arity _ (p.slide i))
    (any_arity _ (p.complement.slide i)) (h i)

theorem Proper.sizes : P.rank+(1-P).rank=Fintype.card D ∧
    ∀ i, 0<(part P i).rank ∧ (part P i).rank<Fintype.card D := by
  have h := halves p.idempotent
  have a : P.rank≠0 := fun e => p.nonzero ((Rank.zero_iff _).mp e)
  have b : (1-P).rank≠0 := fun e => p.complement.nonzero ((Rank.zero_iff _).mp e)
  exact ⟨h,fun i => by cases i <;> simp only [part,Bool.false_eq_true,ite_false,ite_true] <;> omega⟩

end Holant.Framework.Sliding
