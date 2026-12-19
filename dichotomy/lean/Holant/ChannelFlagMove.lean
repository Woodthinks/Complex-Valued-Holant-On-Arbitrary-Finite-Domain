import Holant.ChannelFlagGrade

/-!
# Interpretation of successful LP tests

A marked LP produces a block-preserving change followed by a strict
refinement. The scalar LP acts in the current coordinates and removes
active coefficients. Each result uses rational weights.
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


variable (f : Input K D I)

def Rational (w : C → D → ℝ) := ∀ c i, ∃ q : ℚ, w c i = q

theorem uniform {w : C × D → ℝ} (v : W) (t : I v → D) (r : Cell K pin p v t) :
    degree pin (fun c i => w (c,p c i)) v (word K pin p v t r) =
      Program.sumAt (patch pin p f) w ⟨v,t⟩ := by
  refine sum_congr rfl fun i _ => ?_
  exact congrArg (signed (dual pin v i)) (congrArg (fun a => w (edge pin v i,a))
    (label K _ _ _))

variable [Fintype C]

theorem delete {w : C × D → ℚ}
    (hw : Poly.Feasible (Program.scalar (patch pin p f)) (Poly.lift w))
    {a : Program.Label (patch pin p f)} (ha : Program.present (patch pin p f) a)
    (hs : Program.sumAt (patch pin p f) (Poly.lift w) a < 0) :
    let z := fun c i => Poly.lift w (c,p c i)
    Safe pin f z ∧ ¬ Fixed pin f z ∧ Scalar p z ∧ Rational z := by
  refine ⟨?_,?_,fun c i j e => by simp only [e],fun _ _ => ⟨_,rfl⟩⟩
  · intro v r hr
    obtain ⟨t,s,rfl⟩ := word_surjective K pin p v r
    rw [uniform pin p f]
    exact Program.scalar_iff.mp hw _ ⟨s,hr⟩
  · obtain ⟨v,t⟩ := a
    obtain ⟨r,hr⟩ := ha
    intro h
    have e := h v (word K pin p v t r) hr
    exact hs.ne ((uniform pin p f (w := Poly.lift w) v t r).symm.trans e)

variable [Finite K]

omit [Fintype C] [DecidableEq D] in
theorem choose_frame (y : Tuple K (Family K p)) : ∃ b, Fits y b := by
  choose b hb using fun a => sorted_exists (y a)
  exact ⟨b,fun a => (hb a).1⟩

variable [Fintype (Program.Column (patch pin p f))]

omit [Fintype C] in
theorem refine_mark {x : Program.Column (patch pin p f) → ℚ}
    {a : Program.Mark (patch pin p f)}
    (h : Poly.Feasible (Program.matrix (patch pin p f) (Program.pin (patch pin p f) a)) (Poly.lift x))
    (ha : Program.Witness (patch pin p f) a (Poly.lift x)) :
    let y := Program.recovered (patch pin p f) (Poly.lift x)
    ∀ b, Fits y b →
      Respects p (gauge p b) ∧ Safe pin (Many.Local.act pin (gauge p b) f) (read p y b) ∧
        ¬ Scalar p (read p y b) ∧ Rational (read p y b) := by
  intro y b hb
  obtain ⟨hy,hs⟩ := Program.witness_recover h ha
  refine ⟨fun _ => preserves_unit _ _, (safe_iff pin p f y b hb).mp hy,
    split_read pin p f y b hs hb, ?_⟩
  have e (z : C × D) (u : Family K p z) : ∃ q : ℚ, (y z).ht u = q := by
    obtain ⟨v,j,rfl⟩ := has_home pin z
    exact Program.witness_rational h ha v j u
  intro c i
  exact e (c,(number K (p c) i).1) _


end Physical

end Holant.Channel.Filtration