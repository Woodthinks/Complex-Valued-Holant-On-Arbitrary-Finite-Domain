import Holant.DescentBundle

/-! Strict decrease of the number of incident nonzero coordinates.
A deletion is simultaneous at both ends, including on a loop. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Descent

open Finset
open scoped Classical
variable {k : Type} [Field k]
open Channel.Filtration Physical Weight
variable {C W D : Type} {I A : W → Type}

def Occurs {B : Type} [Zero B] (pin : (Σ u,I u) ≃ C × Bool) (f : Input B D I)
    (a : C × D) : Prop :=
  ∃ (u : W) (r : I u → D) (i : I u), f u r ≠ 0 ∧ edge pin u i = a.1 ∧ r i = a.2

def size {B : Type} [Zero B] [Fintype C] [Fintype D] (pin : (Σ u,I u) ≃ C × Bool)
    (f : Input B D I) := #{a | Occurs pin f a}

variable {v : Place k} {P : Pattern C D I A} {ℓ : C → D → D}
    [Fintype W] [Fintype C] [Fintype D] [∀ u, Fintype (I u)] [∀ u, Fintype (A u)]
    {L : C → Submodule ℚ (D → ℚ)} {s : (Σ u,A u) → ℚ} (H : P.Selection L s)
    {p : ℕ} {f : Input ℂ D I} {g : Input v.A D I}

theorem Model.decrease (h : Model v p P ℓ s f g)
    (ha : ¬ ∀ u x, keep H u (P.tuple u x)) :
    size P.pin (face ℓ H g) < size P.pin f := by
  have sub (a : C × D) (h' : Occurs P.pin (face ℓ H g) a) :
      Occurs P.pin f a ∧ P.survives H.m a.1 (ℓ a.1 a.2) := by
    obtain ⟨u,r,i,hg,hc,hr⟩ := h'
    have hh : keep H u (kind P.pin ℓ u r) := by
      by_contra hn
      exact hg (ite_eq_right hn)
    rw [face,ite_eq_left hh] at hg
    obtain ⟨x,_,e⟩ := (h.form u r).resolve_left fun t => hg t.1
    refine ⟨⟨u,r,i,?_,hc,hr⟩,?_⟩
    · rw [e]
      exact mul_ne_zero (power_ne _ _) fun he => hg (Subtype.ext he)
    rw [← hc,← hr]
    exact hh i
  apply card_lt_card
  constructor
  · intro a h'
    exact mem_filter.mpr ⟨mem_univ _,(sub a (mem_filter.mp h').2).1⟩
  intro hle
  apply ha
  intro u x i
  obtain ⟨r,hr,he⟩ := (h.active u _).mpr ⟨x,rfl⟩
  have hg : g u r ≠ 0 := fun e => hr (by simp [reduce,e])
  obtain ⟨y,_,hy⟩ := (h.form u r).resolve_left fun t => hg t.1
  let a := (edge P.pin u i,r i)
  have ho : Occurs P.pin f a := by
    refine ⟨u,r,i,?_,rfl,rfl⟩
    rw [hy]
    exact mul_ne_zero (power_ne _ _) fun ht => hg (Subtype.ext ht)
  have hn := (sub a (mem_filter.mp (hle (mem_filter.mpr ⟨mem_univ _,ho⟩))).2).2
  rw [← he]
  exact hn

end Holant.Descent
