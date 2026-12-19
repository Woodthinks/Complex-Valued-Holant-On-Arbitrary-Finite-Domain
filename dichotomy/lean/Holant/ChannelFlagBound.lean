import Holant.ChannelFlagLinkMean
import Holant.ChannelFlagBruhat

/-!
# Filtration bounds on rectangular matrices

The bound is a shift of height, measured in the output filtration
minus the input filtration. Composition adds bounds and passing to
the inverse of a filtered isomorphism preserves them.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Controlled

open Matrix Finset Link
open scoped Classical

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] {u : X → ℝ} {v : Y → ℝ} {w : Z → ℝ}

def Bound (u : X → ℝ) (v : Y → ℝ) (r : ℝ) (A : Matrix Y X K) :=
  ∀ i j, A i j ≠ 0 → v i - u j ≤ r

variable {r s : ℝ} {A : Matrix Y X K} {B : Matrix Z Y K}

omit [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] in
theorem bound_zero : Bound u v 0 A ↔ Down u v A := by
  simp [Bound,Down]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype X] [Fintype Z] in
theorem Bound.mul (hb : Bound v w s B) (ha : Bound u v r A) : Bound u w (s+r) (B*A) := by
  intro i j h
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero h
  have he := add_le_add (hb i k (left_ne_zero_of_mul hk)) (ha k j (right_ne_zero_of_mul hk))
  rwa [sub_add_sub_cancel] at he

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype X] [Fintype Z] in
theorem Bound.after (hb : Down v w B) (ha : Bound u v r A) : Bound u w r (B*A) := by
  simpa using (bound_zero.mpr hb).mul ha

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype X] [Fintype Z] in
theorem Bound.before (hb : Bound v w s B) (ha : Down u v A) : Bound u w s (B*A) := by
  simpa using hb.mul (bound_zero.mpr ha)

omit [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] in
theorem Bound.sum {I : Type} {S : Finset I} {F : I → Matrix Y X K}
    (h : ∀ i ∈ S, Bound u v r (F i)) : Bound u v r (∑ i ∈ S, F i) := by
  intro i j e
  rw [Matrix.sum_apply] at e
  obtain ⟨k,hk,he⟩ := exists_ne_zero_of_sum_ne_zero e
  exact h k hk i j he

omit [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] in
theorem Bound.smul (h : Bound u v r A) (c : K) : Bound u v r (c • A) :=
  fun i j e => h i j (right_ne_zero_of_mul e)

omit [Fintype X] [Fintype Y] in
theorem single_bound (i : Y) (j : X) (c : K) :
    Bound u v (v i-u j) (Matrix.single i j c) := by
  intro a b h
  by_cases he : a = i
  · subst a
    by_cases e : b = j
    · rw [e]
    simp [Matrix.single,Ne.symm e] at h
  simp [Matrix.single,Ne.symm he] at h

theorem of_unit (g : (Matrix X X K)ˣ) :
    ∃ A : Map K X X, A.val = g.val ∧ A.back = g.inv :=
  ⟨⟨g.val,g.inv,g.val_inv,g.inv_val⟩,rfl,rfl⟩

theorem cost_le {A : Map K X Y} (h : Down u v A.val) :
    ∑ j, v j ≤ ∑ i, u i := by
  obtain ⟨e,he⟩ := A.matching
  rw [← e.sum_comp]
  exact sum_le_sum fun _ _ => h _ _ (he _)

theorem cost_eq {a b : X → ℝ} {g : (Matrix X X K)ˣ} (h : Triangular.Iso a b g) :
    ∑ i, b i = ∑ i, a i := by
  let A : Map K X X := ⟨g.val,g.inv,g.val_inv,g.inv_val⟩
  exact le_antisymm (cost_le (A := A) h.1) (cost_le (A := A.inv) h.2)

theorem balanced_iso {a b : X → ℝ} {g : (Matrix X X K)ˣ}
    (h : Down a b g.val) (e : ∑ i, b i = ∑ i, a i) : Triangular.Iso a b g :=
  (⟨g.val,g.inv,g.val_inv,g.inv_val⟩ : Map K X X).filtered h e

def conj (g : (Matrix X X K)ˣ) (M : Matrix X X K) := g.val * M * g.inv

theorem conj_mul (g : (Matrix X X K)ˣ) (M N : Matrix X X K) :
    conj g (M*N) = conj g M * conj g N := by
  rw [conj,conj,conj,mul_assoc _ g.inv,← mul_assoc g.inv,← mul_assoc g.inv,g.inv_val,one_mul]
  simp only [mul_assoc]


end Controlled
end Holant.Channel.Filtration