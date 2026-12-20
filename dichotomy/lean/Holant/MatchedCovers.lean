import Holant.BouquetPassingHull
import Holant.ClassicalConditionalNormalize
import Holant.Whole

/-! The trace-one test on nonzero minimum-norm representatives.
A failure keeps both the particular representative and its original base. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Many
open Cook.Directed Matrix Pauli
open scoped ComplexOrder MatrixOrder

variable {D : Type} [Fintype D] [DecidableEq D] {F : Alphabet D} {G : Instance F}

/-- A physical test written in the normalization of the whole-base criterion. -/
def Representative.Matched (R : Representative G) : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y]
    (P : Placement (Color G) D X) (Q : Placement (Color G) D Y)
    {M : Channel.Op (X × Y)}, (P.pair Q).Allows (start R.val) M →
    M.PosSemidef → M ≠ 0 → Channel.Matched ((trace M)⁻¹ • M)

def MatchedOnCovers (F : Alphabet D) : Prop :=
  ∀ (G : Instance F) (R : Representative G), R.val ≠ 0 → R.Matched

def LiveWhole (F : Alphabet D) : Prop :=
  ∀ (G : Instance F) (R : Representative G), R.val ≠ 0 → Physical (start R.val)

theorem pass_iff_trace {X Y : Type} [Fintype X] [Fintype Y] (M : Channel.Op (X × Y)) :
    Reader.Pass M ↔ (M.PosSemidef → M ≠ 0 → Channel.Matched ((trace M)⁻¹ • M)) := by
  constructor
  · intro hp hpos hn
    obtain ⟨c, _, B, eq⟩ := hp hpos hn
    exact ⟨B, (B.trace_normalize M c eq).symm⟩
  · intro h hpos hn
    exact ⟨_, inv_ne_zero (mt hpos.trace_eq_zero_iff.mp hn), h hpos hn⟩

theorem Representative.matched_iff (R : Representative G) :
    R.Matched ↔ Physical (start R.val) := by
  constructor
  · intro h
    refine ⟨start_one R.val, fun _ => ⟨()⟩, balanced_start R.balanced, ?_⟩
    intro X Y _ _ P Q M hM
    exact (pass_iff_trace M).mpr (h P Q hM)
  · intro h X Y _ _ P Q M hM
    exact (pass_iff_trace M).mp (h.positive P Q hM)

theorem matched_iff_liveWhole : MatchedOnCovers F ↔ LiveWhole F :=
  ⟨fun h G R hn => R.matched_iff.mp (h G R hn),
   fun h G R hn => R.matched_iff.mpr (h G R hn)⟩

variable [Nonempty D]

theorem matched_of_directed (pass : Directed.Passes F) : MatchedOnCovers F :=
  matched_iff_liveWhole.mpr fun G R _ => whole_of_directed pass G R

theorem Representative.hard_on_failure (R : Representative G) (h : ¬ R.Matched) :
    CoverHard G :=
  R.failure (mt R.matched_iff.mpr h)

theorem hard_on_unmatched (h : ¬ MatchedOnCovers F) :
    Difficult F ∧ ∃ G : Instance F, CoverHard G ∧
      ∃ R : Representative G, R.val ≠ 0 ∧ ¬ R.Matched := by
  unfold MatchedOnCovers at h
  push Not at h
  obtain ⟨G, R, hn, hf⟩ := h
  have hard := R.hard_on_failure hf
  exact ⟨hard.hard, G, hard, R, hn, hf⟩

end Holant.Many
