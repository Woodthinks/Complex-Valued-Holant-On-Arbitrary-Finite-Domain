import Holant.ClassicalCycle
import Holant.ClassicalLayout

/-!
# Local pinning for a closed route

Each final prefix label determines either a conjugation, the normalized
trace map, or failure of compatibility. The algorithm tests the actual
trace. Its indicator is supplied by the contraction of a common power
of the reduced matrix-space map.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

namespace Cycle

open Matrix Transitions

structure Returns (J K : Type) [Field K] where
  X : J → Type
  [dec : ∀ j, DecidableEq (X j)]
  [fin : ∀ j, Fintype (X j)]
  w : ∀ j, Matrix (X j) (X j) K
  inv : ∀ j, Matrix (X j) (X j) K
  inverse : ∀ j, inv j * w j = 1
  unit : ∀ j, (Fintype.card (X j) : K) ≠ 0

attribute [instance] Returns.dec Returns.fin

namespace Returns

variable {I J K : Type} [Field K] (R : Returns J K)

def scalar : Option (J × Bool) → K
  | none => 0
  | some (_,false) => 1
  | some (j,true) => (R.w j).trace

def moment (m : ℕ) : Option (J × Bool) → K
  | none => 0
  | some (j,false) => gate m (normalized (R.X j) K)
  | some (j,true) => gate m (conjugation (R.w j) (R.inv j))

variable [Fintype J] [DecidableEq J]

theorem detects :
    ∃ m : ℕ, 0 < m ∧ m ≤ ∏ j, Fintype.card (R.X j) ∧
      ∀ y, R.moment m y ≠ 0 ↔ R.scalar y ≠ 0 := by
  obtain ⟨m,hm,hb,h⟩ := common_gate R.w R.inv R.inverse R.unit
  refine ⟨m,hm,hb,?_⟩
  rintro (_|⟨j,_|_⟩)
  · rfl
  · exact iff_of_true (h j).2 one_ne_zero
  exact (h j).1

variable [DecidableEq K] {E : I → Type} [DecidableEq I]

def check (code : Row E → Option (J × Bool)) (x : Row E) : Bool :=
  decide (R.scalar (code x) ≠ 0)

def test (L : Learning.Catalog E) (z : Row E) (is : List I)
    (code : Row E → Option (J × Bool)) : Constraint E :=
  Constraint.bounded L z is (R.check code)

attribute [local instance] tupleSort Family.tupleEq

variable {σ A : Type} {D : σ → Type} [CommRing A] [Fintype K]
  [Fintype I] [∀ t, Fintype (D t)] {s : I → σ}
  (C : Family D) (φ : A →+* ℂ) (ρ : A →+* K)

theorem valid (L : Learning.Catalog (D ∘ s)) (z : Tuple D s) (is : List I)
    (code : Tuple D s → Option (J × Bool))
    (hc : ∀ x y, (∀ i ∈ is, x i = y i) → code x = code y)
    (ha : ∀ m : ℕ, 0 < m → m ≤ ∏ j, Fintype.card (R.X j) →
      C.residue φ ρ s (R.moment m ∘ code)) :
    C.Valid φ ρ s (R.test L z is code) := by
  refine ⟨Constraint.bounded_sound _ _ (fun x y h => by simp [check,hc x y h]),?_⟩
  obtain ⟨m,hm,hb,he⟩ := R.detects
  obtain ⟨f,hf,h⟩ := ha m hm hb
  have hs : (R.test L z is code).rel = {x | ρ (f x) ≠ 0} := by
    ext x
    change decide (R.scalar (code x) ≠ 0) = true ↔ ρ (f x) ≠ 0
    rw [decide_eq_true_eq,← he,show R.moment m (code x) = ρ (f x) from congrFun h x]
  rw [hs]
  exact (C.integral φ).support ρ hf

end Returns

end Cycle

end Holant.ClassicalSum

