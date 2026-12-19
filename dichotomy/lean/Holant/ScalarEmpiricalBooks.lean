import Holant.ChannelFlagEmpiricalChart
import Holant.ClassicalRouteFramedReverse
import Holant.ChannelFlagBooksChoices

/-! Assemble one coefficient book in the common physical placement.
The wire contribution to its passage menu is always zero or one. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace Holant.Many.Restart.EmpiricalScan.Placed
open Matrix Pauli Cook.Directed Channel Channel.Filtration Gauge
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection
open scoped Classical

def passageMenu (J : FiniteForm.Menu) : FiniteForm.Menu where
  values := insert 0 (insert 1 J.values)
  finite := (J.finite.insert 1).insert 0
  algebraic := by
    rintro x (rfl|rfl|hm)
    · exact isAlgebraic_zero
    · exact isAlgebraic_one
    · exact J.algebraic x hm

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] [Fintype W] [DecidableEq W] {I : W → Type}
  [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} {s : EmpiricalScan d b} {M J : FiniteForm.Menu}
  (P : Placed s M)

theorem framed_wire {x y : s.Selection.Point} {U : Matrix (SpaceAt x) (SpaceAt y) ℂ}
    (g : s.Selection.Wire x y U) : (chosen P.slots x).val * U * (chosen P.slots y).valᵀ = U := by
  have e := g.reverse.framed_sides P.opposite
  rw [Matrix.transpose_transpose] at e
  rw [e,Matrix.mul_assoc,← Matrix.transpose_mul,Channel.rot_right,Matrix.transpose_one,Matrix.mul_one]

theorem selected_of_pairs (f : Input ℂ D I)
    (hp : ∀ (w : W) (a : s.Selection.LabelsAt w) (c : ℂ)
      (h : Change.Ready (c • s.Selection.ketAt f w a)) (i j : s.Selection.Positions w),
      h.Bond i j → ∀ Q : Change.Paired (c • s.Selection.ketAt f w a) i j,
      let x := s.Selection.point w a i
      let y := s.Selection.point w a j
      let T : Matrix (SpaceAt x) (SpaceAt y) ℂ := Q.W
      ¬s.Selection.hit f x → ∃ z : ℂ,z ≠ 0 ∧
        ∀ u v, (z • ((chosen P.slots x).val * T * (chosen P.slots y).valᵀ)) u v ∈ J.values) :
    Selected P.charts P.slots f (passageMenu J) := by
  refine ⟨fun x _ h => P.marked x h,?_⟩
  have hw {x y : s.Selection.Point} {U : Matrix (SpaceAt x) (SpaceAt y) ℂ}
      (g : s.Selection.Wire x y U) :
      ∀ i j,(1 : ℂ) * ((chosen P.slots x).val * U * (chosen P.slots y).valᵀ) i j ∈
        (passageMenu J).values := by
    intro i j
    rw [P.framed_wire g,one_mul,g.delta]
    by_cases h : HEq i j
    · exact Or.inr (Or.inl (ite_eq_left h))
    · exact Or.inl (ite_eq_right h)
  intro x y T h hx
  cases h with
  | forward t a => exact ⟨1,one_ne_zero,hw (.forward t a)⟩
  | backward t a => exact ⟨1,one_ne_zero,hw (.backward t a)⟩
  | pair v a c H i j e Q =>
    obtain ⟨z,hz,he⟩ := hp v a c H i j e Q hx
    exact ⟨z,hz,fun i j => Or.inr (Or.inr (he i j))⟩

theorem empirical_books (t : ∀ u,Local.Directions (s.r.localDirections u))
    (h : Selected P.charts P.slots (s.r.updated s.adjusted t) J) :
    Nonempty (∀ w, Plan.Viewed.Book P.slots (s.r.updated s.adjusted t)
      (Plan.Viewed.sectorList M J (spectra D b) (Sites.budget (Fintype.card D) b)) w) :=
  P.viewed.books s.w t s.z d.valid d.aligned s.prepared s.fitted s.spectral h (s.phased_complete t)

end Holant.Many.Restart.EmpiricalScan.Placed
