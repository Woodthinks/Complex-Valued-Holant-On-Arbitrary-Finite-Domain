import Holant.ManyAlgebraic
import Holant.ManySupply
import Holant.PlacementPositive
import Holant.ClassicalStage

/-!
# The matched-marginal test over a whole base

We keep one state space per edge of an arbitrary instance. The tensor
product of the vertex labels is a single operator. A sheet of this
operator contributes all the vertices of the base exactly once.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Cook.Directed Pauli Rank Oracle Matrix

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] {F : Alphabet D}

theorem start_common {T : Op C D} (h : Alg T) : Common (start T) := by
  have h₀ : Common (∅ : Set (Gate (root C) D)) := ⟨⊥,inferInstance,by simp⟩
  have h₁ : Alg (physical T) := fun x y => h _ _
  have h₂ : Alg (1 : Gate (root C) D) := by
    intro i j
    rw [Matrix.one_apply]
    split
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  apply ((h₀.insert h₁).insert h₂).mono
  rintro _ ⟨_|_,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

variable (G : Instance F)

structure Representative where
  val : Op (Color G) D
  limit : val ∈ closure (orbit (network G))
  balanced : Balanced val
  algebraic : Alg val
  minimal : ∀ V ∈ closure (orbit (network G)), normSq val ≤ normSq V

theorem representative_exists : Nonempty (Representative G) := by
  obtain ⟨T,h,b,a,m⟩ := algebraic_minimum (network G) (algebraic_cover G)
  exact ⟨⟨T,h,b,a,m⟩⟩

variable {G}

theorem Representative.values (R : Representative G) (b : Sheets (Color G)) :
    b.value R.val = partition (expand G b) := by
  rw [partition_expand,closure_value R.limit]

theorem Representative.exact (R : Representative G) : trace R.val = partition G := by
  rw [← value_trivial,closure_value R.limit,value_trivial,trace_network]

theorem Representative.unique (R S : Representative G) : ∃ u, turn u R.val = S.val :=
  covers_separate R.balanced S.balanced (fun b => (R.values b).trans (S.values b).symm)

/-- All positive return tests on every ordered pair of bundles. -/
def Whole (F : Alphabet D) := ∀ G : Instance F, ∀ R : Representative G, Physical (start R.val)

def CoverHard (G : Instance F) : Prop := Hard (onSheets G) (answers G)

theorem CoverHard.hard (h : CoverHard G) : Difficult F :=
  h.enlarge (Encoding.valid F) (fun b => ⟨expand G b,rfl,rfl⟩)

variable [Nonempty D]

theorem Representative.failure (R : Representative G) (hf : ¬ Physical (start R.val)) :
    CoverHard G :=
  Placement.from_nonphysical (legal G) (supply_on_cover G R.limit).finite
    (start_one R.val) (fun _ => ⟨()⟩) (start_common R.algebraic) (balanced_start R.balanced) hf

theorem hard_of_failure (h : ¬ Whole F) :
    Difficult F ∧ ∃ G : Instance F, CoverHard G ∧ ∃ R : Representative G, ¬ Physical (start R.val) := by
  unfold Whole at h
  push Not at h
  obtain ⟨G,R,hr⟩ := h
  have hf := R.failure hr
  exact ⟨hf.hard,G,hf,R,hr⟩

theorem stage (h : Whole F) (R : Representative G) (hn : R.val ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ Assembly.Stage (Input.position (root (Color G)) D)
      (start R.val) (c • Input.array (physical R.val)) := by
  apply Input.stage (h G R) (one_shape (start_gate R.val)).openCone
  intro e
  apply hn
  ext i j
  exact congrArg (fun M : Gate (root (Color G)) D => M (line.symm i) (line.symm j)) e

end Holant.Many
