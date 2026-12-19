import Holant.ChannelFlagDistribution
import Holant.ChannelFlagLP

/-!
# Rows for an incidence distribution

Each chart has a signed support test, box and order inequalities, a
mass constraint and a possible ban. The coefficients depend only on
the transformed support, the pivots and the choice of marked frames.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration

open Module Finset
open scoped Classical

variable {K E W : Type} [Field K] {V : E → Type}
  [∀ e, AddCommGroup (V e)] [∀ e, Module K (V e)]


namespace Poly
variable {I : Type}

def polar (a : Bool) (u : Row I) : Row I := if a then -u else u

@[simp] theorem eval_polar [Fintype I] (x : I → ℝ) (a : Bool) (u : Row I) :
    eval (polar a u) x = signed a (eval u x) := by
  cases a <;> simp [polar,signed]

theorem polar_nonneg [Fintype I] (x : I → ℝ) (u : Row I) :
    (∀ a, 0 ≤ eval (polar a u) x) ↔ eval u x = 0 := by
  simp only [Bool.forall_bool,eval_polar,signed,ite_false,ite_true,Bool.false_eq_true,neg_nonneg]
  exact ⟨fun h => le_antisymm h.2 h.1,fun h => ⟨h.ge,h.le⟩⟩

end Poly

namespace Patch

open Poly

variable {I : Type}

abbrev Check (P : Patch K V) :=
  Unit ⊕ (Σ j : P.Occ, P.Idx j × Bool) ⊕ (Σ j : P.Occ, P.Idx j × P.Idx j) ⊕
    (Σ t : P.Label, P.Cell t)

abbrev Weight (P : Patch K V) (I : Type) := ∀ j : P.Occ, P.Idx j → Row I

variable (P : Patch K V) (b : P.Chart) (u : Row I) (z : P.Weight I)

def check : P.Check → Row I :=
  Sum.elim (fun _ => u) <| Sum.elim
    (fun a => u + polar a.2.2 (z a.1 a.2.1)) <| Sum.elim
    (fun a => if a.2.1 ≤ a.2.2 then z a.1 a.2.2 - z a.1 a.2.1 else 0)
    (fun a => if P.Enabled b a.1 a.2 then
      -∑ i, polar (P.dual i) (z (P.pick a.1 i) (a.2 i)) else 0)

def order (j : P.Occ) (i k : P.Idx j) : P.Check := .inr (.inr (.inl ⟨j,i,k⟩))

variable [Fintype I] (x : I → ℝ)

theorem check_order (j : P.Occ) {i k : P.Idx j} (hik : i ≤ k) :
    eval (P.check b u z (P.order j i k)) x = eval (z j k) x - eval (z j i) x := by
  simp only [order,check,Sum.elim_inl,Sum.elim_inr,ite_eq_left hik,eval_sub]

theorem check_iff : Feasible (P.check b u z) x ↔
    P.Sample b (eval u x) (fun j i => eval (z j i) x) := by
  constructor
  · intro h
    refine ⟨h (.inl ()),?_,?_,?_⟩
    · intro j i
      have h₁ := h (.inr (.inl ⟨j,i,false⟩))
      have h₂ := h (.inr (.inl ⟨j,i,true⟩))
      simp [check,signed] at h₁ h₂
      exact ⟨by linarith,by linarith⟩
    · intro j i k hik
      have hl := h (P.order j i k)
      rw [P.check_order b u z x j hik] at hl
      exact sub_nonneg.mp hl
    · intro t r hr
      have hl := h (.inr (.inr (.inr ⟨t,r⟩)))
      simpa only [check,Sum.elim_inr,ite_eq_left hr,eval_neg,eval_sum,eval_polar,neg_nonneg,score]
        using hl
  · intro h
    rintro (_|⟨j,i,a⟩|⟨j,i,k⟩|⟨t,r⟩)
    · exact h.pos
    · obtain ⟨h₁,h₂⟩ := h.bound j i
      cases a <;> simp [check,signed] <;> linarith
    · by_cases hik : i ≤ k
      · rw [show Sum.inr (Sum.inr (Sum.inl ⟨j,i,k⟩)) = P.order j i k from rfl,
          P.check_order b u z x j hik]
        exact sub_nonneg.mpr (h.ordered j hik)
      · simp [check,hik]
    · by_cases hr : P.Enabled b t r
      · simpa only [check,Sum.elim_inr,ite_eq_left hr,eval_neg,eval_sum,eval_polar,neg_nonneg,score]
          using h.safe t r hr
      · simp [check,hr]


end Patch

end Holant.Channel.Filtration