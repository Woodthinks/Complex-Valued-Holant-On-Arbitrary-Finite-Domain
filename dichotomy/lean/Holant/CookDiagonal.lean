import Holant.CookVisitProgram

/-!
# Hardness of a diagonal interaction

All hypotheses on the available directed diagrams occur in the single
solver argument. The conclusion is hardness in the stack-machine model,
uniformly over every completion of the promised oracle.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.TwoWire
open Oracle Channel Channel.Mixing
open scoped Kronecker

variable {D I S : Type} [Fintype D] [DecidableEq D] [Fintype I]
variable {P : I → Op D} {W : Matrix I I ℝ} {R : Presentation ℂ}
variable {ε : Bool} {ok : Answer → Prop} {encode answer : S → Word}

theorem graph_solver (h : Sector.Family P W)
    (s : Solver ε ok R (withId (graphArray P W))) :
    MultiGraph.WeightedSolver ε ok R W (fun i => Sector.size (P i)) := by
  intro X enc G g
  exact (s _ g.schedule).cong (fun x => (G x).simulation h)

theorem hard_of_sector (legal : ∃ a, Matches encode answer a)
    (h : Sector.Family P W) (w : ∀ i j, Fractional R.map (W i j : ℂ))
    (s : Solver true (Matches encode answer) R (withId (graphArray P W))) :
    Hard encode answer :=
  MultiGraph.hard_of_weighted legal h.strict w
    (fun i => Sector.size_pos (P i) (h.idem i) (h.nonzero i)) (graph_solver h s)

theorem hard_of_diagonal (legal : ∃ a, Matches encode answer a)
    (h : DiagonalGraph P W) (w : ∀ i j, Fractional R.map (W i j : ℂ))
    (s : Solver true (Matches encode answer) R (withId (graphArray P W))) :
    Hard encode answer :=
  hard_of_sector legal (Sector.of_diagonal h) w s

variable (A : Type) [Fintype A] [DecidableEq A] [Nonempty A]

theorem ancillary (h : DiagonalGraph P W) :
    DiagonalGraph (fun i => P i ⊗ₖ (1 : Op A)) W := by
  refine ⟨?_,?_,?_,?_,?_,h.positive,h.strict⟩
  · intro i
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,h.hermitian]
  · intro i
    rw [← Matrix.mul_kronecker_mul,h.idem,one_mul]
  · intro i j e
    rw [← Matrix.mul_kronecker_mul,h.orth i j e,Matrix.zero_kronecker]
  · intro i e
    obtain ⟨a⟩ := ‹Nonempty A›
    apply h.nonzero i
    ext u v
    have q := congrArg (fun M : Op (D × A) => M (u,a) (v,a)) e
    simpa [Matrix.kronecker_apply] using q
  · suffices e : (∑ i, P i ⊗ₖ (1 : Op A)) = (∑ i, P i) ⊗ₖ (1 : Op A) by
      rw [e,h.total,Matrix.one_kronecker_one]
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [Matrix.sum_apply,Matrix.kronecker_apply,Finset.sum_mul]

theorem hard_with_ancilla (legal : ∃ a, Matches encode answer a)
    (h : DiagonalGraph P W) (w : ∀ i j, Fractional R.map (W i j : ℂ))
    (s : Solver true (Matches encode answer) R
      (withId (graphArray (fun i => P i ⊗ₖ (1 : Op A)) W))) :
    Hard encode answer :=
  hard_of_diagonal legal (ancillary A h) w s

end Holant.Cook.TwoWire
