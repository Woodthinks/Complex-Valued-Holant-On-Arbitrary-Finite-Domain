import Holant.MachineFiber
import Holant.ClassicalSummation

/-!
# One scalar compiler for affine quadratic and classical inputs

A projective direction on a coordinate fiber is a congruence for the
ordinary affine ternary operation. Together with elimination closure
this verifies the hypotheses of the scalar evaluator.
-/

set_option autoImplicit false
namespace Holant.Oracle.Polar
open Transitions ClassicalSum

variable {ι K : Type} (D : ι → Type) [∀ i, AddCommGroup (D i)] [Field K]

def affine : Malcev D where
  op _ x y z := x-y+z
  left := by intros; simp
  right := by intros; simp

variable [DecidableEq ι] (i : ι)

def single : D i →+ Row D :=
  AddMonoidHom.mk' (fun a => Function.update 0 i a) (by
    intro x y
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj])

def clear : Row D →+ Row D :=
  AddMonoidHom.mk' (fun x => Function.update x i 0) (by
    intro x y
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj])

variable {D} (f : Row D → K)
omit [Field K] in
theorem rows_fiber (x : Row D) :
    rows i f x = fiber (single D i) f (clear D i x) := by
  funext a
  apply congrArg f
  funext j
  by_cases hj : j = i
  · subst j; simp [single,clear]
  · simp [hj,single,clear]

variable [∀ i, Fintype (D i)]

theorem sumAt_eq : sumAt i f = aggregate (single D i) f := by
  funext x
  apply Fintype.sum_equiv (Equiv.subRight (x i))
  intro z
  apply congrArg f
  funext j
  by_cases hj : j = i
  · subst j; simp [single]
  · simp [hj,single]

variable [DecidableEq K] {f}

omit [∀ i, Fintype (D i)] in
theorem congruence (h : Regular f) (l : List (D i)) (hl : ∀ a, a ∈ l) :
    Congruence (affine D) (active (rows i f)) (colorOf l (rows i f)) := by
  have rule (x y z : Row D) :
      rows i f (mix (affine D) x y z) =
        fiber (single D i) f (clear D i x - clear D i y + clear D i z) := by
    change rows i f (x-y+z) = _
    rw [rows_fiber,map_add,map_sub]
  constructor
  · intro x y z hx hy hz
    change Live (rows i f _) at hx hy hz ⊢
    rw [rows_fiber] at hx hy hz
    rw [rule]
    exact h.fiber_stable _ hx hy hz
  · intro x y z a b c hx hy hz ha hb hc ex ey ez
    change Live (rows i f _) at hx hy hz ha hb hc
    rw [rows_fiber] at hx hy hz ha hb hc
    simp only [colorOf,rows_fiber] at ex ey ez
    unfold colorOf
    rw [rule,rule]
    exact h.fiber_congruence _ hl hx hy hz ha hb hc ex ey ez

theorem admits (L : Learning.Catalog D) {p : ℕ} [CharP K p]
    (hp : ∀ i, Fintype.card (D i) < p) :
    Admits L (Regular (G := Row D) (K := K)) where
  closed := by
    intro g h i
    rw [sumAt_eq]
    exact h.aggregate _ (hp i)
  support h := ⟨affine D,fun _ _ _ hx hy hz => h.stable hx hy hz⟩
  classes h i := ⟨affine D,congruence i h _ (L.full i)⟩

end Holant.Oracle.Polar
