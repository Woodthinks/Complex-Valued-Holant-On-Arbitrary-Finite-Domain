import Holant.MachineScope

/-! Adding a compiled support constraint and joining a variable
family of constraints with it. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding Transitions ClassicalSum
variable {X : Type} {enc : X → Word} {S : X → Schema} {n : X → ℕ} {d : ℕ}
variable {v w : ∀ x, Constraint (S x).D} {c : ∀ x, Fin (n x) → Constraint (S x).D}

theorem TestAccess.cong (h : TestAccess enc S v) (he : ∀ x, v x = w x) :
    TestAccess enc S w := funext he ▸ h

theorem TestAccess.cases {p : X → Prop} (hp : Tests enc p)
    (h : TestAccess (fun x : {x // p x} => enc x.val)
      (fun x => S x.val) (fun x => v x.val))
    (k : TestAccess (fun x : {x // ¬p x} => enc x.val)
      (fun x => S x.val) (fun x => v x.val)) :
    TestAccess enc S v where
  test := by
    intro Y code r u hr hu
    apply Tape.bool
    apply Tape.cases _ (hp.read r hr)
    · exact Tape.of_bool (h.test (fun y : {y // p (r y)} => ⟨r y.val,y.property⟩) _ (hr.pullback Subtype.val)
        (hu.read Subtype.val (.identity _)))
    · exact Tape.of_bool (k.test (fun y : {y // ¬p (r y)} => ⟨r y.val,y.property⟩) _ (hr.pullback Subtype.val)
        (hu.read Subtype.val (.identity _)))
  query := by
    intro Y code r u hr hu
    apply Tape.cases _ (hp.read r hr)
    · exact h.query (fun y : {y // p (r y)} => ⟨r y.val,y.property⟩) _ (hr.pullback Subtype.val)
        (hu.read Subtype.val (.identity _))
    · exact k.query (fun y : {y // ¬p (r y)} => ⟨r y.val,y.property⟩) _ (hr.pullback Subtype.val)
        (hu.read Subtype.val (.identity _))

theorem Constraints.withBase (b : Constraints enc S c) (h : TestAccess enc S v) :
    Constraints enc S (fun x => Constraint.withBase (v x) (c x)) where
  count := b.count.add (.const _ 1)
  get := by
    intro Y code r i hr hi
    apply TestAccess.cases hi.zero
    · have a := h.read (r ∘ Subtype.val) (hr.pullback (fun y : {y // (i y).val = 0} => y.val))
      apply a.cong
      intro y
      have hz : i y.val = 0 := Fin.ext y.property
      simp [hz,Constraint.withBase]
    · let U := {y // (i y).val ≠ 0}
      let j (y : U) : Fin (n (r y.val)) :=
        ⟨(i y.val).val-1,by have := (i y.val).isLt; have := y.property; omega⟩
      have t := b.get (r ∘ Subtype.val) j (hr.pullback Subtype.val)
        ((hi.sub (.const _ 1)).pullback Subtype.val)
      apply t.cong
      intro y
      have hz : i y.val = (j y).succ := Fin.ext (by
        have := y.property
        simp only [j,Fin.val_succ]
        omega)
      simp [hz,Constraint.withBase]

theorem Constraints.join (b : Constraints enc S c) (h : TestAccess enc S v)
    (g : Catalogued enc S d) (m : ℕ) :
    Searchable enc S (fun x => Constraint.joinAll (S x).L m (Constraint.withBase (v x) (c x))) := by
  let z := fun x => Constraint.withBase (v x) (c x)
  have a := b.withBase h
  apply g.conjunction (t := fun x i => (z x i).test) (q := fun x i => (z x i).query) m b.count
  · exact fun r i hr hi => (a.get r i hr hi).query
  · exact fun r i hr hi => (a.get r i hr hi).test

end Holant.Oracle
