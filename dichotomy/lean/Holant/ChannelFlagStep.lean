import Holant.ChannelFlagCount
import Holant.ChannelFlagMove

/-!
# Certified local steps

The two forms of progress are witnessed by a rational exponent vector,
a product of block matrices and the exact new local tables. The relation
can therefore be used without recording any transcendental flag data.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Physical

open Module Finset Fiber
open scoped Classical

variable {K D C W : Type} {I : W → Type} [Field K] [Fintype D] [DecidableEq D]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  (pin : (Σ v, I v) ≃ C × Bool) (p : C → D → D)


theorem act_one (f : Input K D I) : Many.Local.act pin 1 f = f := by
  funext v r
  unfold Many.Local.act
  rw [sum_eq_single_of_mem r (mem_univ _)]
  · simp
  · intro s _ h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    apply mul_eq_zero_of_left
    apply prod_eq_zero (mem_univ i)
    simp [hi,hi.symm]

omit [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)] in
theorem respects_one : Respects p (1 : Group K C D) := by
  intro c
  have h : Stays (p c) (1 : Matrix D D K) := by
    intro i j e
    by_cases hi : i = j
    · rw [hi]
    · simp [hi] at e
  exact ⟨h,h⟩

def Step (f : Input K D I) (q : C → D → D) (t : Input K D I) : Prop :=
  ∃ (g : Group K C D) (w : C → D → ℝ), Respects p g ∧ Rational w ∧
    Safe pin (Many.Local.act pin g f) w ∧ Refines p q w ∧
    t = grade pin (Many.Local.act pin g f) w ∧
    (¬ Scalar p w ∨ (p = q ∧ g = 1 ∧ ¬ Fixed pin f w))

variable [Fintype C] {p} {q : C → D → D} {f t : Input K D I} {pin}

theorem Step.grading (h : Step pin p f q t) (hf : Graded pin p f) : Graded pin q t := by
  obtain ⟨g,w,hg,_,_,hq,rfl,_⟩ := h
  exact graded_step pin p hf hg hq

theorem Step.decreases [Fintype W] (h : Step pin p f q t) : bound q t < bound p f := by
  obtain ⟨g,w,_,_,_,hq,rfl,hs|⟨rfl,rfl,hs⟩⟩ := h
  · exact bound_refine p hq hs _ _
  · rw [act_one]
    exact bound_delete pin p f hs

variable [Finite K] [Fintype (Program.Column (patch pin p f))]

omit [Fintype C] in
theorem marked_step {a : Program.Mark (patch pin p f)} {x : Program.Column (patch pin p f) → ℚ}
    (h : Poly.Feasible (Program.matrix (patch pin p f) (Program.pin (patch pin p f) a)) (Poly.lift x))
    (ha : Program.Witness (patch pin p f) a (Poly.lift x)) :
    ∃ q t, Step pin p f q t := by
  let y := Program.recovered (patch pin p f) (Poly.lift x)
  obtain ⟨b,hb⟩ := choose_frame p y
  obtain ⟨hg,hs,hn,hr⟩ := refine_mark pin p f h ha b hb
  obtain ⟨q,hq⟩ := refine_exists p (read p y b)
  exact ⟨q,_,gauge p b,read p y b,hg,hr,hs,hq,rfl,Or.inl hn⟩

omit [Finite K] [Fintype (Program.Column (patch pin p f))] in
theorem scalar_step {w : C × D → ℚ}
    (hw : Poly.Feasible (Program.scalar (patch pin p f)) (Poly.lift w))
    {a : Program.Label (patch pin p f)} (ha : Program.present (patch pin p f) a)
    (hs : Program.sumAt (patch pin p f) (Poly.lift w) a < 0) :
    ∃ t, Step pin p f p t := by
  obtain ⟨safe,hf,sc,hr⟩ := delete pin p f hw ha hs
  refine ⟨_,1,_,respects_one p,hr,?_,?_,rfl,Or.inr ⟨rfl,rfl,hf⟩⟩
  · rw [act_one]
    exact safe
  · exact fun c i j => ⟨fun h => ⟨h,sc c i j h⟩,And.left⟩


end Physical

end Holant.Channel.Filtration