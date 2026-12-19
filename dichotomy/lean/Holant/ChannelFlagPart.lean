import Holant.ChannelFlagLocalAct

/-!
# Restricting tests to the weight tuples

Projection to one tuple of blocks commutes with its blockwise action.
Anchors survive all invertible changes on the blocks and arbitrary
nonzero scalar factors in the primal and dual.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Local

open Matrix Finset
open scoped Classical ComplexConjugate

variable {K I D : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

variable {p : I → D → D} {f d : Data K I D} {g : Physical.Group K I D}

theorem Anchor.transport (h : Anchor p f d) (hg : Physical.Respects p g) :
    Anchor p (action (plain g) f) (action (opposite g) d) := by
  refine ⟨(invariant g f d).trans_ne h.nz,?_⟩
  intro a ha w hw hs
  rw [← action_plain] at hs
  rw [← action_opp]
  exact h.safe _ (fun i => Triangular.block_mul (ha i) (hg i)) w hw hs

omit [DecidableEq D] in
theorem action_smul (A : Family K I D) (a : K) (f : Data K I D) (x : I → D) :
    action A (a • f) x = a * action A f x := by
  simp only [action,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun y _ => mul_left_comm _ _ _

theorem Anchor.scale (h : Anchor p f d) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    Anchor p (a • f) (b • d) := by
  constructor
  · have e : pairing (a • f) (b • d) = b * a * pairing f d := by
      simp only [pairing,Pi.smul_apply,smul_eq_mul,mul_sum]
      exact sum_congr rfl fun y _ => by ring
    rw [e]
    exact mul_ne_zero (mul_ne_zero hb ha) h.nz
  · intro g hg w hw hs y hy
    rw [action_smul] at hy
    exact h.safe g hg w hw (fun x hx => hs x (by rw [action_smul]; exact mul_ne_zero ha hx))
      y (right_ne_zero_of_mul hy)

def labels (p : I → D → D) (x : I → D) := fun i => p i (x i)

def part (p : I → D → D) (t : I → D) (f : Data K I D) : Data K I D :=
  fun x => if labels p x = t then f x else 0

theorem part_action {A : Family K I D} (h : ∀ i, Fiber.Stays (p i) (A i))
    (t : I → D) (f : Data K I D) :
    action A (part p t f) = part p t (action A f) := by
  funext x
  simp only [action,part]
  have e : (if labels p x = t then ∑ y, kernel A x y * f y else 0) =
      ∑ y, if labels p x = t then kernel A x y * f y else 0 := by
    split
    · rfl
    · simp
  rw [e]
  refine sum_congr rfl fun y _ => ?_
  by_cases hk : kernel A x y = 0
  · simp [hk]
  have he : labels p x = labels p y :=
    funext fun i => h i _ _ (fun e => hk (prod_eq_zero (mem_univ i) e))
  rw [he,mul_ite,mul_zero]

def Profile (p : I → D → D) (f d : Data K I D) : Prop :=
  ∀ t, (part p t f = 0 ∧ part p t d = 0) ∨ Anchor p (part p t f) (part p t d)

theorem Profile.dualSafe (h : Profile p f d) : DualSafe p f d := by
  intro g hg w hw hs x hx
  let t := labels p x
  have hn : action (opposite g) (part p t d) x ≠ 0 := by
    rw [part_action (A := opposite g) (p := p) (fun i j k e => ((hg i).2 k j e).symm)]
    simpa [part,t] using hx
  rcases h t with h₀|h₁
  · simp [h₀.2,action] at hn
  refine h₁.safe g hg w hw ?_ x hn
  rw [part_action (p := p) (A := plain g) (fun i => (hg i).1)]
  intro y hy
  exact hs y (fun e => hy (by simp [part,e]))

theorem Profile.feasible (h : Profile p f d) (hg : Physical.Respects p g)
    {w : I → D → ℝ} (hw : Physical.Centered p w)
    {t : I → D} (ht : ∃ r, f r ≠ 0 ∧ labels p r = t) :
    ∃ x, labels p x = t ∧ action (plain g) f x ≠ 0 ∧ 0 ≤ value w x := by
  rcases h t with h₀|h₁
  · obtain ⟨r,hr,hk⟩ := ht
    exact (hr (by simpa [part,hk] using congrFun h₀.1 r)).elim
  obtain ⟨x,hx,hv⟩ := h₁.feasible hg hw
  rw [part_action (p := p) (A := plain g) (fun i => (hg i).1)] at hx
  by_cases e : labels p x = t
  · exact ⟨x,e,by simpa [part,e] using hx,hv⟩
  simp [part,e] at hx


end Local
end Holant.Channel.Filtration