import Holant.SixScores
import Holant.SixDiagonal
import Holant.SixBound

/-! Character equations detected on three ket and three bra copies yield
infinitesimal symmetries of the full synchronized algebra. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Gauge Channel.Corners Channel.Mixing Interpolation Matrix Finset
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {S : Set (Op I)}
    {U : Rot I} {p : I → ℂ} {x : I → ℝ}

structure Admits (S : Set (Op I)) : Prop where
  one : (1 : Op I) ∈ S
  mul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S
  full : ∀ A, tab A ∈ cone (tab '' S) → A ∈ S
  mix : ∀ A, Has S A → A ∈ S

theorem Admits.power (h : Admits S) {A : Op I} (ha : A ∈ S) (n : ℕ) : A^n ∈ S := by
  induction n with
  | zero => rw [pow_zero]; exact h.one
  | succ n ih => rw [pow_succ]; exact h.mul _ ih _ ha

theorem Admits.angles (h : Admits S) (hp : rotateDiagonal U p ∈ S)
    (hn : ∀ i, p i ≠ 0) (hx : matrix (collisions p) ℝ x = 0) (s : ℝ) :
    rotateDiagonal U (circle ∘ (s • x)) ∈ S := by
  apply h.mix
  apply diagonal_interpolation U p _ (fun n _ => has (h.power hp n))
  · intro a hz
    exact (prod_ne_zero_iff.mpr (fun i _ =>
      mul_ne_zero (hn (a i).1) (star_ne_zero.mpr (hn (a i).2))) hz).elim
  intro a b he
  have h' : score x a - score x b = 0 := congrFun hx ⟨(a,b),he⟩
  rw [rate_circle,rate_circle,score_scale,score_scale,sub_eq_zero.mp h']

theorem Admits.direction (h : Admits S) (hp : rotateDiagonal U p ∈ S)
    (hn : ∀ i, p i ≠ 0) (hx : matrix (collisions p) ℝ x = 0) : x ∈ toral S U := by
  let w : (Σ n : ℕ, Fin n → I) → ℝ := fun a => ∑ i,x (a.2 i)
  obtain ⟨s,hs⟩ := separates w
  change realRotate U x ∈ tangent S
  apply tangent_from_diagonal h.one h.mul (subset_cone _ ⟨_,h.angles hp hn hx s,rfl⟩)
  intro n i j he
  have hc : (∑ k,x (i k)) = ∑ k,x (j k) := by
    apply hs ⟨n,i⟩ ⟨n,j⟩
    simp only [w,mul_sum,circle_sum]
    exact he
  simpa only [Complex.ofReal_sum] using congrArg Complex.ofReal hc

theorem Admits.turn (h : Admits S) (hx : x ∈ toral S U) :
    rotateDiagonal U (circle ∘ x) ∈ S := by
  have ht := h.full _ (angleGate_allowed h.one h.mul
    ((toral S U).smul_mem (2 * Real.pi) hx))
  unfold angleGate at ht
  convert ht using 2
  funext i
  simp only [circle, Function.comp_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

end Holant.Six
