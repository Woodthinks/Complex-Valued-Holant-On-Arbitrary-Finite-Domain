import Framework.Cube
import Framework.Switch

/-! The real eight-port indicator, with two selected states in an
arbitrary domain. Its distinct columns preclude every proper cut. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Holant.Framework.BinaryCode
open Matrix Structure
open scoped Classical ComplexConjugate
variable {D : Type} (e : K ↪ D)

def indicator (x : Fin 8 → D) : ℂ :=
  if ∃ y ∈ cube, (e ∘ y)=x then 1 else 0

theorem support {x : Fin 8 → D} : indicator e x ≠ 0 ↔ ∃ y ∈ cube, (e ∘ y)=x := by
  simp [indicator]

theorem embed {x : Fin 8 → K} : indicator e (e ∘ x) ≠ 0 ↔ x ∈ cube := by
  rw [support]
  constructor
  · rintro ⟨y,m,h⟩
    exact (show y=x from funext fun j => e.injective (congrFun h j)) ▸ m
  · exact fun m => ⟨_,m,rfl⟩

theorem connected : Indecomposable (indicator e) := by
  have t := (embed e).mpr (Submodule.zero_mem cube)
  refine ⟨fun z => t (congrFun z _),fun s p l hs => cube_cut s p l ?_⟩
  intro x m
  have b := (splits_iff_minors _ _).mp hs (e ∘ x) (e ∘ 0)
  have a := mul_ne_zero ((embed e).mpr m) t
  rw [b] at a
  have eq : mix s (e ∘ x) (e ∘ 0) = e ∘ mask s x := by
    funext j
    by_cases h : j ∈ s <;> simp [mix,mask,h]
  rw [eq] at a
  exact (embed e).mp (mul_ne_zero_iff.mp a).1

def alphabet : Alphabet D where
  count := 1
  arity _ := 8
  entry _ := indicator e
  algebraic _ x := by
    unfold indicator
    split
    · exact isAlgebraic_one
    · exact isAlgebraic_zero

theorem real (i : Fin (alphabet e).count) (x) :
    conj ((alphabet e).entry i x)=(alphabet e).entry i x := by
  change conj (indicator e x)=indicator e x
  unfold indicator
  split <;> simp

def equal : Code (Fin 2) where
  carrier := {x | x 0=x 1}
  zero_mem' := rfl
  add_mem' {x y} a b := congrArg₂ (·+·) (show x 0=x 1 from a) (show y 0=y 1 from b)
  smul_mem' a x h := congrArg (a * ·) (show x 0=x 1 from h)

theorem equal_dual : Dual equal := by
  intro y
  constructor
  · intro a x b
    rw [dotProduct,Fin.sum_univ_two,show y 0=y 1 from a,show x 0=x 1 from b]
    exact CharTwo.add_self_eq_zero _
  intro h
  have k := h 1 (show (1 : Fin 2 → K) 0=(1 : Fin 2 → K) 1 from rfl)
  change y 0=y 1
  simpa [dotProduct,Fin.sum_univ_two,plus_zero] using k

def codes (i : (alphabet e).Label) : Code (Fin ((alphabet e).degree i)) :=
  match i with
  | none => equal
  | some _ => cube

theorem dual_codes (i : (alphabet e).Label) : Dual (codes e i) := by
  cases i
  · exact equal_dual
  · exact cube_dual

theorem affine (π : D → K) {x} (m : x ∈ cube) : π ∘ (e ∘ x) ∈ cube := by
  let a := π (e 0)
  let b := π (e 1)
  have eq : π ∘ (e ∘ x) = (b-a) • x + a • (1 : Fin 8 → K) := by
    funext j
    rcases bit (x j) with t | t <;> simp [t,a,b]
  rw [eq]
  exact cube.add_mem (cube.smul_mem _ m) (cube.smul_mem _ cube_dual.ones)

variable [DecidableEq D]

def flip := Equiv.swap (e 0) (e 1)

theorem flip_bit (u z : K) : (if u=1 then flip e (e z) else e z) = e (z+u) := by
  rcases bit u with rfl|rfl
  · simp
  rcases bit z with rfl|rfl <;> simp [flip,CharTwo.add_self_eq_zero]

theorem invariant (w : Fin 8 → K) (h : w ∈ cube) (x : Fin 8 → D) :
    indicator e (act (flip e) w x) = indicator e x := by
  have act1 (u : Fin 8 → K) : act (flip e) w (e ∘ u) = e ∘ (u+w) := by
    funext j
    rw [act_apply]
    exact flip_bit e _ _
  have inv (y : Fin 8 → D) : act (flip e) w (act (flip e) w y) = y := by
    funext j
    by_cases k : w j=1 <;> simp [act_apply,k,flip]
  have k (y : Fin 8 → D) (a : ∃ u ∈ cube, e ∘ u=y) :
      ∃ u ∈ cube, e ∘ u=act (flip e) w y := by
    obtain ⟨u,b,rfl⟩ := a
    exact ⟨_,cube.add_mem b h,(act1 u).symm⟩
  have eq : (∃ u ∈ cube, e ∘ u=act (flip e) w x) ↔ ∃ u ∈ cube, e ∘ u=x :=
    ⟨fun a => inv x ▸ k _ a,k x⟩
  by_cases a : ∃ u ∈ cube, e ∘ u=x
  · simp only [indicator,ite_eq_left a,ite_eq_left (eq.mpr a)]
  · simp only [indicator,ite_eq_right a,ite_eq_right (mt eq.mp a)]

end Holant.Framework.BinaryCode
