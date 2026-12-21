import Holant.BinaryPairing
import Mathlib.Tactic.Ring

/-! Cuts of tensors on arbitrary finite sets. Keeping unused coordinates
as dummy variables makes all iterated marginal calculations literal. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Holant.Framework.Ports
open scoped ComplexConjugate
variable {A D : Type} [DecidableEq A]

abbrev Table (A D : Type) := (A → D) → ℂ

def paste (s : Finset A) (x y : A → D) (i : A) := if i ∈ s then x i else y i

def On (s : Finset A) (f : Table A D) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

def Sep (f : Table A D) (s : Finset A) : Prop :=
  ∀ x y, f x * f y = f (paste s x y) * f (paste s y x)

variable {f g : Table A D} {s t : Finset A}

omit [DecidableEq A] in
theorem On.mono (h : On s f) (le : s ⊆ t) : On t f :=
  fun x y e => h x y fun i hi => e i (le hi)

theorem On.sep (h : On s f) : Sep f s := by
  intro x y
  rw [h (paste s x y) x (by intro i hi; simp [paste,hi]),
    h (paste s y x) y (by intro i hi; simp [paste,hi])]

theorem On.away (h : On t f) (st : Disjoint s t) : Sep f s := by
  have e (x y : A → D) : f (paste s x y) = f y := by
    apply h; intro i hi
    simp [paste,Finset.disjoint_right.mp st hi]
  intro x y
  rw [e,e,mul_comm]

theorem Sep.mul (e : Sep f s) (h : Sep g s) : Sep (fun x => f x * g x) s := by
  intro x y
  dsimp only
  rw [mul_mul_mul_comm,e,h,mul_mul_mul_comm]

theorem Sep.scale {c : ℂ} (e : Sep f s) : Sep (fun x => c * f x) s := by
  intro x y
  dsimp only
  rw [mul_mul_mul_comm,e,mul_mul_mul_comm]

theorem Sep.unscale {c : ℂ} (hc : c ≠ 0) (e : Sep (fun x => c * f x) s) :
    Sep f s := by
  intro x y
  have eq := e x y
  dsimp only at eq
  rw [mul_mul_mul_comm,mul_mul_mul_comm c (f (paste s x y))] at eq
  exact mul_left_cancel₀ (mul_ne_zero hc hc) eq

theorem Sep.pin (h : Sep f s) (t : Finset A) (u : A → D) :
    Sep (fun x => f (paste t x u)) (s ∩ t) := by
  have e (x y : A → D) :
      paste t (paste (s ∩ t) x y) u = paste s (paste t x u) (paste t y u) := by
    funext i
    by_cases a : i ∈ s <;> by_cases b : i ∈ t <;> simp [paste,a,b]
  intro x y
  dsimp only
  rw [e,e,h]

theorem Sep.inter (h : Sep f s) (k : Sep f t) : Sep f (s ∩ t) := by
  by_cases hz : f = 0
  · subst f; intro; simp
  obtain ⟨u,hu⟩ := Function.ne_iff.mp hz
  change f u ≠ 0 at hu
  apply Sep.unscale hu
  have eq : (fun x => f u * f x) =
      fun x => f (paste t x u) * f (paste t u x) :=
    funext fun x => (mul_comm _ _).trans (k x u)
  rw [eq]
  apply (h.pin t u).mul
  have e (x y : A → D) : paste t u (paste (s ∩ t) x y) = paste t u y := by
    funext i
    by_cases hi : i ∈ t <;> simp [paste,hi]
  intro x y
  dsimp only
  rw [e,e,mul_comm]

variable [Fintype A]

theorem paste_compl (s : Finset A) (x y : A → D) : paste sᶜ x y = paste s y x := by
  funext i
  by_cases h : i ∈ s <;> simp [paste,h]

theorem Sep.compl (h : Sep f s) : Sep f sᶜ := by
  intro x y
  rw [paste_compl,paste_compl,mul_comm,h]

theorem Sep.union (h : Sep f s) (k : Sep f t) : Sep f (s ∪ t) := by
  simpa using (h.compl.inter k.compl).compl

theorem Sep.diff (h : Sep f s) (k : Sep f t) : Sep f (s \ t) := by
  rw [show s \ t = s ∩ tᶜ by ext; simp]
  exact h.inter k.compl

omit [Fintype A] in
theorem restrict (s : Finset A) (u : A → D) (f : Table A D) :
    On s (fun x => f (paste s x u)) := by
  intro x y e
  dsimp only
  apply congrArg f
  funext i
  by_cases hi : i ∈ s
  · simp [paste,hi,e i hi]
  · simp [paste,hi]

end Holant.Framework.Ports
