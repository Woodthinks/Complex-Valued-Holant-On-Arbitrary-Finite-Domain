import Holant.BinaryFactors
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Sum.Basic

/-! Contracting a pair of ports in a product of unary and binary factors.
The factors meeting either port become one factor, possibly a scalar.
Every untouched factor keeps its own index. -/

set_option autoImplicit false
noncomputable section

namespace Holant.BinaryFactors
open scoped Classical

variable {A J D : Type}

private def incident (p : Bool ⊕ A → J) (j : J) : Prop :=
  ∃ c : Bool, p (.inl c) = j

private def assign (p : Bool ⊕ A → J) (a : A) : Option {j // ¬ incident p j} :=
  if h : incident p (p (.inr a)) then none else some ⟨_, h⟩

private theorem assign_none (p : Bool ⊕ A → J) (a : A) :
    assign p a = none ↔ incident p (p (.inr a)) := by
  by_cases h : incident p (p (.inr a)) <;> simp [assign, h]

private theorem assign_some (p : Bool ⊕ A → J) (a : A) (j : {j // ¬ incident p j}) :
    assign p a = some j ↔ p (.inr a) = j.val := by
  unfold assign
  split
  next h =>
    exact ⟨fun e => by contradiction, fun e => (j.property (e ▸ h)).elim⟩
  next =>
    exact ⟨fun e => congrArg Subtype.val (Option.some.inj e),
      fun e => congrArg some (Subtype.ext e)⟩

private theorem incident_card [Fintype J] (p : Bool ⊕ A → J) :
    Fintype.card {j // incident p j} ≤ 2 := by
  let f (c : Bool) : {j // incident p j} := ⟨p (.inl c), c, rfl⟩
  rw [← Fintype.card_bool]
  apply Fintype.card_le_of_surjective f
  rintro ⟨j, c, e⟩
  exact ⟨c, Subtype.ext e⟩

private theorem card_bound {T : Type} {a b : Fintype T}
    (h : @Fintype.card T a ≤ 2) : @Fintype.card T b ≤ 2 := by
  cases Subsingleton.elim a b
  exact h

/-- The two contracted ports and all remaining ports in the merged
factor inject together into at most two original fibres. -/
private theorem assign_short [Fintype A] [Fintype J] {p : Bool ⊕ A → J} (hp : Short p) :
    Short (assign p) := by
  rintro (_ | j)
  · let U := {a : A // assign p a = none}
    let S := Σ j : {j // incident p j}, {a : Bool ⊕ A // p a = j.val}
    let inc : Bool ⊕ U → Bool ⊕ A := Sum.map id Subtype.val
    have inj : Function.Injective inc :=
      Function.Injective.sumMap Function.injective_id Subtype.val_injective
    have hit (z : Bool ⊕ U) : incident p (p (inc z)) := by
      rcases z with c | a
      · exact ⟨c, rfl⟩
      · exact (assign_none p a.val).mp a.property
    let e (z : Bool ⊕ U) : S := ⟨⟨_, hit z⟩, ⟨inc z, rfl⟩⟩
    have he : Function.Injective e := fun _ _ h =>
      inj (congrArg (fun w : S => w.2.val) h)
    have bound : Fintype.card S ≤ 4 := by
      unfold S
      rw [Fintype.card_sigma]
      calc
        _ ≤ ∑ _j : {j // incident p j}, 2 := Finset.sum_le_sum fun j _ => hp j.val
        _ ≤ 4 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact Nat.mul_le_mul_right 2 (incident_card p)
    have le := (Fintype.card_le_of_injective e he).trans bound
    rw [Fintype.card_sum, Fintype.card_bool] at le
    have hU : Fintype.card U ≤ 2 := by omega
    exact card_bound hU
  · let e (a : {a // assign p a = some j}) : {z : Bool ⊕ A // p z = j.val} :=
      ⟨.inr a.val, (assign_some p a.val j).mp a.property⟩
    refine card_bound ((Fintype.card_le_of_injective e ?_).trans (hp j.val))
    exact fun _ _ h => Subtype.ext (Sum.inr.inj (congrArg Subtype.val h))

private def newFactor [Fintype J] [Fintype D] (p : Bool ⊕ A → J)
    (g : J → (Bool ⊕ A → D) → ℂ) (s : D) :
    Option {j // ¬ incident p j} → (A → D) → ℂ
  | none, x => ∑ d : D, ∏ j : {j // incident p j}, g j.val (Sum.elim (fun _ => d) x)
  | some j, x => g j.val (Sum.elim (fun _ => s) x)

private theorem newFactor_local [Fintype J] [Fintype D] {p : Bool ⊕ A → J}
    {g : J → (Bool ⊕ A → D) → ℂ} (hg : Local p g) (s : D) :
    Local (assign p) (newFactor p g s) := by
  rintro (_ | i) x y eq
  · simp only [newFactor]
    refine Finset.sum_congr rfl fun d _ => Finset.prod_congr rfl fun j _ => ?_
    apply hg
    rintro (c | a) ha
    · rfl
    · exact eq a ((assign_none p a).mpr (ha.symm ▸ j.property))
  · simp only [newFactor]
    apply hg
    rintro (c | a) ha
    · rfl
    · exact eq a ((assign_some p a i).mpr ha)

theorem contract [Fintype A] [Fintype D] [Nonempty D] {f : ((Bool ⊕ A) → D) → ℂ}
    (h : Factored f) : Factored (fun x : A → D => ∑ d : D, f (Sum.elim (fun _ => d) x)) := by
  obtain ⟨J, _, p, g, hp, hg, prod⟩ := h
  let s := Classical.choice ‹Nonempty D›
  refine ⟨Option {j // ¬ incident p j}, inferInstance, assign p, newFactor p g s,
    assign_short hp, newFactor_local hg s, ?_⟩
  intro x
  rw [Fintype.prod_option]
  simp only [newFactor, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [prod, ← Fintype.prod_subtype_mul_prod_subtype (incident p)]
  apply congrArg
  refine Finset.prod_congr rfl fun j _ => ?_
  apply hg
  rintro (c | a) ha
  · exact (j.property ⟨c, ha⟩).elim
  · rfl

end Holant.BinaryFactors
