import Holant.ChannelFlagSurveyReduction

/-! A scalar on a complete local block changes only the retained factor of
its fine tiles. Their directed pair occurrences and seeds are unchanged. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
open Matrix
open scoped Classical

namespace Physical
open Controlled

section Local

variable {K D R : Type} [Field K] [Fintype D] [DecidableEq D]
  [Fintype R] [DecidableEq R] {E : R → Format D} {A : Fine E}

def Tile.scale (P : Tile A K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : Tile A K :=
  { P with f := a • P.f, d := b • P.d, flat := P.flat.scale ha hb }

omit [Fintype D] [Fintype R] [DecidableEq R] in
theorem Tile.scale_raw (P : Tile A K) (s : R → Bool) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (rev : Bool) (x : (P.form s).Key) :
    ((P.scale ha hb).form s).raw rev x = (if rev then b else a) * (P.form s).raw rev x := by
  cases rev
  · exact mul_assoc a (P.f x.1) _
  · exact mul_assoc b (P.d x.1) _

variable {s : R → Bool} {f d f' d' : Local.Data K R D}

def Survey.scale (L : Survey E s f d) (a b : L.T → K)
    (ha : ∀ t,a t ≠ 0) (hb : ∀ t,b t ≠ 0)
    (hf : ∀ t x, f' ((L.fine t).row x) = a t * f ((L.fine t).row x))
    (hd : ∀ t x, d' ((L.fine t).row x) = b t * d ((L.fine t).row x))
    (hcover : ∀ x, f' x ≠ 0 → f x ≠ 0) : Survey E s f' d' where
  T := L.T
  fine := L.fine
  tile t := (L.tile t).scale (ha t) (hb t)
  represents t := by
    intro rev x
    calc
      (if rev then d' else f') ((L.tile t).row s x) =
          (if rev then b t else a t) * (if rev then d else f) ((L.tile t).row s x) := by
        cases rev
        · exact hf t (((L.tile t).pack s).symm x)
        · exact hd t (((L.tile t).pack s).symm x)
      _ = (if rev then b t else a t) * ((L.tile t).form s).raw rev x :=
        congrArg ((if rev then b t else a t) * ·) (L.represents t rev x)
      _ = _ := ((L.tile t).scale_raw s (ha t) (hb t) rev x).symm
  cover x hx := L.cover x (hcover x hx)

end Local

variable {K D C W : Type} {I : W → Type} [Field K] [Fintype D] [DecidableEq D]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {pin : (Σ v,I v) ≃ C × Bool} {F : C → Format D} {f d f' d' : Input K D I}

def Surveys.scale (L : Surveys pin F f d) (a b : ∀ v,(L v).T → K)
    (ha : ∀ v t,a v t ≠ 0) (hb : ∀ v t,b v t ≠ 0)
    (hf : ∀ v t x, f' v (((L v).fine t).row x) = a v t * f v (((L v).fine t).row x))
    (hd : ∀ v t x, d' v (((L v).fine t).row x) = b v t * d v (((L v).fine t).row x))
    (hcover : ∀ v x, f' v x ≠ 0 → f v x ≠ 0) : Surveys pin F f' d' :=
  fun v => (L v).scale (a v) (b v) (ha v) (hb v) (hf v) (hd v) (hcover v)

set_option linter.unusedSectionVars false in
theorem Surveys.scale_cohesive {f d f' d' : Input ℂ D I}
    (L : Surveys pin F f d) (h : Surveys.Cohesive L)
    (a b : ∀ v,(L v).T → ℂ) (ha : ∀ v t,a v t ≠ 0) (hb : ∀ v t,b v t ≠ 0)
    (hf : ∀ v t x, f' v (((L v).fine t).row x) = a v t * f v (((L v).fine t).row x))
    (hd : ∀ v t x, d' v (((L v).fine t).row x) = b v t * d v (((L v).fine t).row x))
    (hcover : ∀ v x, f' v x ≠ 0 → f v x ≠ 0) :
    Surveys.Cohesive (L.scale a b ha hb hf hd hcover) := h

set_option linter.unusedSectionVars false in
theorem Surveys.scale_budget (L : Surveys pin F f d) {n : ℕ}
    (h : Link.Form.Budget (combined pin F L) n)
    (a b : ∀ v,(L v).T → K) (ha : ∀ v t,a v t ≠ 0) (hb : ∀ v t,b v t ≠ 0)
    (hf : ∀ v t x, f' v (((L v).fine t).row x) = a v t * f v (((L v).fine t).row x))
    (hd : ∀ v t x, d' v (((L v).fine t).row x) = b v t * d v (((L v).fine t).row x))
    (hcover : ∀ v x, f' v x ≠ 0 → f v x ≠ 0) :
    Link.Form.Budget (combined pin F (L.scale a b ha hb hf hd hcover)) n := by
  let L' := L.scale a b ha hb hf hd hcover
  have he : Link.Form.Occurs (combined pin F L') = Link.Form.Occurs (combined pin F L) := by
    funext i j lhs rhs M
    apply propext
    constructor
    · rintro ⟨t,e⟩
      exact Link.Form.Occurs.pair (A := combined pin F L) t e
    · rintro ⟨t,e⟩
      exact Link.Form.Occurs.pair (A := combined pin F L') t e
  have hs : Link.Form.Seeds (combined pin F L') = Link.Form.Seeds (combined pin F L) := rfl
  change Link.Form.Budget (combined pin F L') n
  unfold Link.Form.Budget at h ⊢
  rw [he,hs]
  exact h

end Physical
end Holant.Channel.Filtration
