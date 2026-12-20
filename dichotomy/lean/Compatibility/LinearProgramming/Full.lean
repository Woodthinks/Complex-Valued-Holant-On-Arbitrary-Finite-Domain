import Compatibility.LinearProgramming.Flag
import Holant.DichotomyTerminal
import Holant.ConnectedFinite
import Holant.UniformTransfer
import Holant.DichotomyClassification
import Holant.RationalHomogeneous

/-! The directed bouquet criterion on an arbitrary nonempty finite
domain with the concrete polynomial-time LP implementation. -/
set_option autoImplicit false
namespace Holant

/-- One deterministic machine and one polynomial for the entire bounded
degree problem, chosen before the residue field and the vertex tables. -/
theorem uniform_residue_evaluation (D : Type) [Fintype D] [DecidableEq D]
    [Nonempty D] (k : ℕ) : Oracle.Modular.UniformResidue.UniformEvaluation D k :=
  Oracle.Modular.UniformResidue.evaluation Compatibility.solver D k

theorem full_dichotomy : FullDichotomy :=
  Oracle.Modular.UniformResidue.full_of_uniform uniform_residue_evaluation

theorem finite_domain_dichotomy {D : Type} [Fintype D] [DecidableEq D]
    [Nonempty D] (F : Alphabet D) : DichotomyFor F :=
  full_dichotomy D F

/-- The evaluation problem, with the fixed hard restriction retained in
the second alternative. No solver or structural witness is an input. -/
theorem evaluation_dichotomy {D : Type} [Fintype D] [DecidableEq D]
    [Nonempty D] (F : Alphabet D) :
    (Directed.Passes F ∧ Easy F) ∨
    (¬ Directed.Passes F ∧ Difficult F ∧
      ∃ G : Gadget F, ¬ Directed.PassesBase G.eval ∧ HardRestriction G) := by
  obtain ⟨easy, hard⟩ := finite_domain_dichotomy F
  by_cases h : Directed.Passes F
  · exact .inl ⟨h, easy h⟩
  · exact .inr ⟨h, hard h⟩

/-- The whole-base test uses nonzero minimum-norm representatives and
normalized positive tests. A failed test gives a hard base and also
a fixed four-port restriction. -/
theorem matched_dichotomy {D : Type} [Fintype D] [DecidableEq D]
    [Nonempty D] (F : Alphabet D) :
    (Many.MatchedOnCovers F → Easy F) ∧
    (¬ Many.MatchedOnCovers F → Difficult F ∧
      (∃ G : Instance F, Many.CoverHard G ∧
        ∃ R : Many.Representative G, R.val ≠ 0 ∧ ¬ R.Matched) ∧
      ∃ B : Gadget F, ¬ Directed.PassesBase B.eval ∧ HardRestriction B) :=
  ⟨easy_of_matched Compatibility.solver uniform_terminal_evaluation, hard_of_unmatched⟩

/-- The normalized test need only be checked on connected instances
with at least one edge. Failure gives two hard restrictions. The connected
base can be chosen with no more vertices than the failing gadget. -/
theorem connected_dichotomy {D : Type} [Fintype D] [DecidableEq D]
    [Nonempty D] (F : Alphabet D) :
    (Many.ConnectedMatched F → Easy F) ∧
    (¬ Many.ConnectedMatched F → Difficult F ∧
      ∃ g : Gadget F, ¬ Directed.PassesBase g.eval ∧ HardRestriction g ∧
        ∃ H : Instance F, H.vertices ≤ g.vertices ∧ Many.Connected H ∧ 0 < H.edges ∧
          Many.CoverHard H ∧ ∃ R : Many.Representative H, R.val ≠ 0 ∧ ¬ R.Matched) := by
  obtain ⟨easy,hard⟩ := finite_domain_dichotomy F
  refine ⟨fun h => easy (Many.directed_iff_connected.mpr h),fun h => ?_⟩
  obtain ⟨d,g,hg,r⟩ := hard (mt Many.directed_iff_connected.mp h)
  exact ⟨d,g,hg,r,Many.connected_obstruction g hg⟩

/-- A finite set of connected incidence patterns is selected before
filling the tables. For every algebraic filling, each failed test on
the list supplies its own fixed hard cover restriction. -/
theorem finite_format_dichotomy {D : Type} [Fintype D] [DecidableEq D]
    [Nonempty D] (F : Alphabet D) :
    ∃ S : Finset (Instance F), (∀ G ∈ S, Many.Connected G ∧ 0 < G.edges) ∧
      ∀ (x : Directed.FormatCoordinates F → ℂ) (hx : ∀ z, IsAlgebraic ℚ (x z)),
        (Directed.Passes (Many.withEntries F x hx) ∧ Easy (Many.withEntries F x hx)) ∨
        (¬ Directed.Passes (Many.withEntries F x hx) ∧ Difficult (Many.withEntries F x hx) ∧
          ∃ G ∈ S, Many.CoverHard (Many.refill F x hx G) ∧
            ∃ R : Many.Representative (Many.refill F x hx G), R.val ≠ 0 ∧ ¬ R.Matched) := by
  obtain ⟨S,hS,tests⟩ := Many.finite_connected_tests F
  refine ⟨S,hS,fun x hx => ?_⟩
  obtain ⟨easy,hard⟩ := finite_domain_dichotomy (Many.withEntries F x hx)
  by_cases h : Directed.Passes (Many.withEntries F x hx)
  · exact .inl ⟨h,easy h⟩
  have failed := mt (tests x hx).mpr h
  push Not at failed
  obtain ⟨G,hG,R,hn,hf⟩ := failed
  exact .inr ⟨h,(hard h).1,G,hG,R.hard_on_failure hf,R,hn,hf⟩

/-- Polynomial time at a fixed alphabet format, including a witness
index on failure. Both the field dimension and all coordinates may vary. -/
theorem recognition_dichotomy {D : Type} [Fintype D] [DecidableEq D]
    [Nonempty D] (F : Alphabet D) : Oracle.Recognition.Recognized F :=
  Oracle.Recognition.recognized F full_dichotomy

/-- At each fixed alphabet format a single machine outputs the column
and either the passing branch or indices of two smallest obstructions. -/
theorem classification_machine {D : Type} [Fintype D] [DecidableEq D]
    [Nonempty D] (F : Alphabet D) : Oracle.Recognition.Classified F :=
  Oracle.Recognition.classified F full_dichotomy

/-- Every alphabet has exactly one structural cell. The twelve cells
outside Q are tractable. On failure the smallest connected witness has
no more vertices than a smallest indecomposable four-port witness. -/
theorem structural_dichotomy {D : Type} [Fintype D] [DecidableEq D]
    [Nonempty D] (F : Alphabet D) : StructuralDichotomy F :=
  structural_of_classified F (classification_machine F)

end Holant
