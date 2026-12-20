import Holant.DichotomyBooked
import Holant.MatchedLiveMenus

/-! The same evaluator works with the whole-base trace-one hypothesis.
In the hard case we keep both a failing whole base and a failing bouquet. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Holant
open Channel.Filtration Oracle Oracle.Modular Oracle.Modular.UniformNormalMenus

def UniformTerminalEvaluation : Prop :=
  ∀ (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (F : Alphabet D)
    (b n : ℕ) (M J R : Pauli.FiniteForm.Menu) (hn : 0 < n),
    RunsBookedTerminal (T := Integral.model F) (b := b) (M := M) (N := J)
      (E := coverExclusions D b M J R hn)

theorem UniformTerminalEvaluation.booked (run : UniformTerminalEvaluation) :
    BookedTerminalEvaluation := by
  intro D _ _ _ F _pass b n M J R hn _arity _frames _covers
  exact run D F b n M J R hn

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {F : Alphabet D}

theorem easy_of_matched (solver : LP.Solver) (run : UniformTerminalEvaluation)
    (h : Many.MatchedOnCovers F) : Easy F := by
  obtain ⟨b,n,M,J,R,hn,hb,frames,covers⟩ := exists_uniform_cover_data F
  obtain ⟨menus⟩ := of_booked_covers hb hn (finite_coverExclusions D b M J R hn) frames covers
  exact menus.easy_live (T := Integral.model F) solver (Many.matched_iff_liveWhole.mp h)
    (RunsBookedTerminal.onLiveWhen hb (run D F b n M J R hn))

theorem hard_of_unmatched (h : ¬ Many.MatchedOnCovers F) :
    Difficult F ∧ (∃ G : Instance F, Many.CoverHard G ∧
      ∃ R : Many.Representative G, R.val ≠ 0 ∧ ¬ R.Matched) ∧
      ∃ B : Gadget F, ¬ Directed.PassesBase B.eval ∧ HardRestriction B :=
  ⟨(Many.hard_on_unmatched h).1, (Many.hard_on_unmatched h).2,
    (hard_alternative (mt Many.matched_of_directed h)).2⟩

end Holant
