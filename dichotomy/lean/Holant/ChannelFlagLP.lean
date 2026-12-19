import Holant.ChannelFlagRows

/-!
# Computing a common support point for real homogeneous constraints

The LP oracle acts on integer equations and rational variables in the
unit cube. The ordering of rows and columns remains a parameter, for use
with concrete polynomial enumerations.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Poly

open Finset Oracle

variable {I J R : Type} [Fintype I]

variable [Fintype J] [DecidableEq J] {n m : ℕ}

abbrev system (a : J → Row I) (r : J ≃ Fin n) (c : Columns I J ≃ Fin m) : LP.System where
  rows := n
  cols := m
  coeff i j := augment a (r.symm i) (c.symm j)
  rhs _ := 0

variable {a : J → Row I} {r : J ≃ Fin n} {c : Columns I J ≃ Fin m}

theorem system_iff (z : Fin m → ℚ) :
    (system a r c).Feasible z ↔
      (∀ j, eval (augment a j) (z ∘ c) = 0) ∧ ∀ i, 0 ≤ z (c i) ∧ z (c i) ≤ 1 := by
  have e (j : J) : (∑ i, ((system a r c).coeff (r j) i : ℚ) * z i) =
      eval (augment a j) (z ∘ c) := by
    rw [← c.sum_comp]
    simp [eval]
  constructor
  · rintro ⟨h,g⟩
    refine ⟨fun j => ?_,fun i => g (c i)⟩
    rw [← e]
    exact (h (r j)).trans (by simp)
  · rintro ⟨h,g⟩
    constructor
    · intro i
      obtain ⟨j,rfl⟩ := r.surjective i
      rw [e,h]
      simp
    · intro j
      obtain ⟨i,rfl⟩ := c.surjective j
      exact g i

theorem active_of_strict {x : I → ℝ} {j : J} (h : Feasible a x)
    (he : 0 < eval (a j) x) :
    (system a r c).Active (c (slack j)) := by
  obtain ⟨y,hy,hp⟩ := rational h
  obtain ⟨u,hu,hm,hd⟩ := augment_exists hy
  refine ⟨u ∘ c.symm,(system_iff _).mpr ?_,?_⟩
  · simp only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id,
      Function.comp_apply,Equiv.symm_apply_apply]
    exact ⟨hm,hu⟩
  · simpa using hd j (hp j he)

def Maximal (a : J → Row I) (x : I → ℝ) : Prop :=
  Feasible a x ∧ ∀ (z : I → ℝ), Feasible a z → ∀ j, 0 < eval (a j) z → 0 < eval (a j) x

def lift (y : I → ℚ) (i : I) : ℝ := y i

theorem solution (s : LP.Solver) {z : Fin m → ℚ} (h : s.solve (system a r c) = some z) :
    Maximal a (lift (decode (z ∘ c))) := by
  obtain ⟨he,hg⟩ := (system_iff _).mp (s.feasible h)
  have e (j : J) : eval (a j) (lift (decode (z ∘ c))) = (z (c (slack j)) : ℝ) := by
    have h₀ := he j
    rw [augment_eq,sub_eq_zero] at h₀
    unfold lift
    rw [eval_cast,h₀]
    rfl
  exact ⟨fun j => (Rat.cast_nonneg.mpr (hg _).1).trans_eq (e j).symm,
    fun _ hx j hj => (Rat.cast_pos.mpr ((s.maximal h _).mpr
      (active_of_strict hx hj))).trans_eq (e j).symm⟩

theorem solve (s : LP.Solver) (a : J → Row I) (r : J ≃ Fin n) (c : Columns I J ≃ Fin m) :
    ∃ z : Fin m → ℚ, s.solve (system a r c) = some z ∧ Maximal a (lift (decode (z ∘ c))) := by
  have ok : (system a r c).Feasible (fun _ => 0) := by
    rw [system_iff]
    simp [eval]
  obtain ⟨z,hz⟩ := (s.exists_iff _).mpr ⟨_,ok⟩
  exact ⟨z,hz,solution s hz⟩

end Holant.Channel.Filtration.Poly
