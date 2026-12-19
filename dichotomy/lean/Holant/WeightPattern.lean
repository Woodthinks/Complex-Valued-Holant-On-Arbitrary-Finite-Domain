import Holant.WeightOptimal

/-! Local labels, including the two incidences of a loop. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight

open Finset
open scoped Classical

variable {W C D : Type} {I A : W → Type}

structure Pattern (C D : Type) {W : Type} (I A : W → Type) where
  pin : (Σ v, I v) ≃ C × Bool
  label : ∀ v, I v → A v → D

namespace Pattern
variable (P : Pattern C D I A)

def atPort (a : Σ v, I v) (d : D) (x : Σ v, A v) :=
  ∃ y : A a.1, P.label a.1 a.2 y = d ∧ x = ⟨a.1,y⟩

def side (b : Bool) (u : C × D) := P.atPort (P.pin.symm (u.1,b)) u.2

theorem at_self (v : W) (j : I v) (d : D) (x : A v) :
    P.atPort ⟨v,j⟩ d ⟨v,x⟩ ↔ P.label v j x = d := by
  constructor
  · rintro ⟨y,h,e⟩
    have hx : x = y := eq_of_heq (Sigma.mk.inj_iff.mp e).2
    rw [hx]
    exact h
  exact fun h => ⟨x,h,rfl⟩

theorem at_other {v w : W} (h : v ≠ w) (j : I v) (d : D) (x : A w) :
    ¬ P.atPort ⟨v,j⟩ d ⟨w,x⟩ := by
  rintro ⟨y,_,e⟩
  exact h (congrArg Sigma.fst e.symm)

variable [Fintype W] [∀ v, Fintype (A v)]

theorem port_mass (p : (Σ v,A v) → ℝ) (v : W) (j : I v) (d : D) :
    mass (P.atPort ⟨v,j⟩ d) p = marginal (P.label v j) (fun y => p ⟨v,y⟩) d := by
  rw [mass,Fintype.sum_sigma,sum_eq_single v]
  · simp only [marginal,P.at_self]
  · intro w _ he
    simp [P.at_other (Ne.symm he)]
  exact fun h => (h (mem_univ _)).elim

theorem side_mass (p : (Σ v,A v) → ℝ) (c : C) (b : Bool) (d : D) :
    mass (P.side b (c,d)) p =
      let a := P.pin.symm (c,b)
      marginal (P.label a.1 a.2) (fun y => p ⟨a.1,y⟩) d :=
  P.port_mass _ _ _ _

variable [Fintype C] [Fintype D] [∀ v, Fintype (I v)]
  {K : Type} [Field K]

def delta (z : C → D → K) (x : Σ v,A v) : K :=
  ∑ i, let a := P.pin ⟨x.1,i⟩
       if a.2 then -(z a.1 (P.label x.1 i x.2)) else z a.1 (P.label x.1 i x.2)

def measure (z : C → D → K) (a : C × Bool) (x : Σ v,A v) :=
  ∑ d, if P.atPort (P.pin.symm a) d x then
    (if a.2 then -z a.1 d else z a.1 d) else 0

omit [∀ v, Fintype (A v)] in
theorem delta_measure (z : C → D → K) (x : Σ v,A v) :
    P.delta z x = ∑ a, P.measure z a x := by
  rcases x with ⟨v,x⟩
  rw [← Equiv.sum_comp P.pin (fun a => P.measure z a ⟨v,x⟩),
    Fintype.sum_sigma,sum_eq_single v]
  · refine sum_congr rfl fun j _ => ?_
    simp [measure,P.at_self]
  · intro w _ he
    simp [measure,P.at_other he]
  exact fun h => (h (mem_univ _)).elim

omit [∀ v, Fintype (A v)] in
theorem adjust_eq (z : C → D → ℝ) :
    adjust (P.side false) (P.side true) (fun i => z i.1 i.2) = P.delta z := by
  ext x
  rw [P.delta_measure,adjust,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_bool,measure,measure,← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  dsimp only [side]
  by_cases h : P.atPort (P.pin.symm (c,true)) d x <;>
    by_cases g : P.atPort (P.pin.symm (c,false)) d x <;> simp [h,g]

end Pattern
end Holant.Weight
