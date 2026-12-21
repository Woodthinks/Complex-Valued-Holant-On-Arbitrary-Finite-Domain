import Framework.PaddingLength

/-! Blank ports use the extra state none. Each padded coefficient is defined by the unique underlying data word when the word has the prescribed form. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.OddLift
open Structure

open scoped ComplexConjugate
variable {D : Type} {k : ℕ} (n : ℕ)

def mark (x : Fin k → D) : Fin (k+n) → Option D :=
  Sum.elim (some ∘ x) (fun _ : Fin n => none) ∘ finSumFinEquiv.symm

theorem marked (x : Fin k → D) (j : Fin k) :
    mark n x (finSumFinEquiv (.inl j))=some (x j) := by simp [mark]

theorem spare (x : Fin k → D) (j : Fin n) :
    mark n x (finSumFinEquiv (.inr j))=none := by simp [mark]

theorem separate : Function.Injective (mark n (D := D) (k := k)) := by
  intro x y h
  funext j
  exact Option.some.inj ((marked n x j).symm.trans ((congrFun h _).trans (marked n y j)))

def padded (f : Tensor D k) : Tensor (Option D) (k+n) := Function.extend (mark n) f 0

theorem padded_mark (f : Tensor D k) (x : Fin k → D) : padded n f (mark n x)=f x :=
  (separate n).extend_apply _ _ _

theorem supported (f : Tensor D k) {y : Fin (k+n) → Option D} (h : padded n f y≠0) :
    y ∈ Set.range (mark n) :=
  Classical.byContradiction fun a => h (Function.extend_apply' (f := mark n) f 0 y a)

theorem nonzero {f : Tensor D k} (h : f≠0) : padded n f≠0 := by
  intro t
  apply h
  funext x
  rw [← padded_mark n f x,t];rfl

theorem algebraic {f : Tensor D k} (h : ∀ x, IsAlgebraic ℚ (f x)) (y : Fin (k+n) → Option D) :
    IsAlgebraic ℚ (padded n f y) := by
  by_cases a : padded n f y=0
  · rw [a];exact isAlgebraic_zero
  obtain ⟨x,rfl⟩ := supported n f a
  rw [padded_mark]; exact h _

theorem real {f : Tensor D k} (h : ∀ x, conj (f x)=f x) (y : Fin (k+n) → Option D) :
    conj (padded n f y)=padded n f y := by
  by_cases a : padded n f y=0
  · rw [a,map_zero]
  obtain ⟨x,rfl⟩ := supported n f a
  rw [padded_mark,h]

end Holant.Framework.OddLift
