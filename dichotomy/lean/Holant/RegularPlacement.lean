import Holant.RegularSync
import Mathlib.Logic.Equiv.Fintype

/-!
# Placing shared tests on sheets

At a vertex the tests come in cycles of equal evaluations at distinct
ports. Put each positive test on its own sheet and put its negative on
the next sheet of its cycle. Padding with zeros then allows an arbitrary
independent permutation at every incidence.
-/
set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Regular

open Physical Finset
open scoped Classical

variable {J D B : Type} {T : J → Type} (δ : J → Bool)

abbrev Tag (T : J → Type) := Σ j, T j

def putTest (e : Tag T ↪ B) (s : Equiv.Perm (Tag T)) (j : J) (x : T j × Bool) :=
  if x.2 = δ j then e ⟨j,x.1⟩ else e (s ⟨j,x.1⟩)

theorem putTest_inj (e : Tag T ↪ B) (s : Equiv.Perm (Tag T))
    (diff : ∀ a, (s a).1 ≠ a.1) (j : J) :
    Function.Injective (putTest δ e s j) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ h
  dsimp only [putTest] at h
  split_ifs at h with hx hy hy
  · have h' := e.injective h
    rw [Sigma.mk.inj_iff] at h'
    exact Prod.ext (eq_of_heq h'.2) (hx.trans hy.symm)
  · exact (diff ⟨j,b⟩ (by have hh := congrArg Sigma.fst (e.injective h.symm); exact hh)).elim
  · exact (diff ⟨j,a⟩ (by have hh := congrArg Sigma.fst (e.injective h); exact hh)).elim
  · have h' := s.injective (e.injective h)
    rw [Sigma.mk.inj_iff] at h'
    exact Prod.ext (eq_of_heq h'.2) (by dsimp; cases u <;> cases v <;> cases δ j <;> simp_all)

def pair (a b t : B) (z : ℝ) := (if a = t then z else 0) - (if b = t then z else 0)

variable {A : Type} [Fintype A]

def sheet (u : A × Bool ↪ B) (z : A → D → ℝ) (t : B) (d : D) :=
  ∑ a, pair (u (a,false)) (u (a,true)) t (z a d)

theorem sheet_pos (u : A × Bool ↪ B) (z : A → D → ℝ) (a : A) (d : D) :
    sheet u z (u (a,false)) d = z a d := by
  simp [sheet,pair]

theorem signed_sheet (u : A × Bool ↪ B) (z : A → D → ℝ) (d : D)
    (σ : Equiv.Perm B) (b : Bool) (k l : A → B)
    (h : ∀ x : A × Bool, σ (if x.2 = b then k x.1 else l x.1) = u x) (t : B) :
    signed b (sheet u z (σ t) d) = ∑ a, pair (k a) (l a) t (z a d) := by
  cases b
  · simp only [signed,Bool.false_eq_true,Bool.true_eq_false,ite_false,sheet,pair,← h,Equiv.apply_eq_iff_eq,ite_true]
  · simp only [signed,ite_true,sheet,pair,← h,Equiv.apply_eq_iff_eq,
      Bool.false_eq_true,ite_false,← Finset.sum_neg_distrib,neg_sub]

theorem cycle_sum [Fintype J] [∀ j, Fintype (T j)]
    (e : Tag T ↪ B) (s : Equiv.Perm (Tag T)) (u : Tag T → ℝ)
    (h : ∀ a, u (s a) = u a) (t : B) :
    ∑ j, ∑ a : T j, pair (e ⟨j,a⟩) (e (s ⟨j,a⟩)) t (u ⟨j,a⟩) = 0 := by
  let z := fun a : Tag T => pair (e a) (e (s a)) t (u a)
  change ∑ j, ∑ a, z ⟨j,a⟩ = 0
  rw [← Fintype.sum_sigma]
  dsimp only [z,pair]
  rw [sum_sub_distrib,sub_eq_zero]
  simpa only [h] using (Equiv.sum_comp s (fun a => if e a = t then u a else 0)).symm

end Holant.Channel.Filtration.Regular
