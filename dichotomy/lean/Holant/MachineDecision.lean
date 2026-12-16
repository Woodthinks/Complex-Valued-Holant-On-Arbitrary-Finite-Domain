import Holant.MachineSlice

/-! A finite case distinction compiled into a stack decision tree.
The hypothesis is stable under re-encoding. In each branch the original
input, together with the truth of that branch, remains available.
-/

set_option autoImplicit false

namespace Holant.Oracle
open Holant.Encoding (unary)

variable {ε : Bool} {ok : Answer → Prop} {X Y Z W : Type} {enc : X → Word}

/-- A value available for finite control. The continuation formulation makes
case elimination compositional even on subsets of the original promise. -/
def Known (ε : Bool) (ok : Answer → Prop) (enc : X → Word) (f : X → Y) : Prop :=
  ∀ ⦃S : Type⦄ ⦃code : S → Word⦄ (a : S → X), Builds ε ok code (fun s => enc (a s)) →
    ∀ out : S → Word, (∀ y : Y, Builds ε ok
      (fun s : {s // f (a s) = y} => code s.val) (fun s => out s.val)) →
    Builds ε ok code out

namespace Known
variable {f : X → Y} {g : X → Z} {P Q : X → Prop}

theorem casesOn (hf : Known ε ok enc f) {out : X → Word}
    (h : ∀ y : Y, Builds ε ok (fun x : {x // f x = y} => enc x.val)
      (fun x => out x.val)) : Builds ε ok enc out :=
  hf id (.identity _) out h

theorem read {S : Type} {code : S → Word} (hf : Known ε ok enc f)
    (a : S → X) (h : Builds ε ok code (fun s => enc (a s))) :
    Known ε ok code (fun s => f (a s)) := by
  intro T base b hb
  exact hf (fun t => a (b t)) (hb.compose (h.pullback b))

theorem atBase (hf : Known ε ok enc f) (n : X → ℕ) :
    Known ε ok (atIndex enc n) (fun s => f s.1) :=
  hf.read Sigma.fst (.base _ _)

theorem const (enc : X → Word) (y : Y) :
    Known ε ok enc (fun _ => y) := by
  intro S code _ _ out h
  exact (h y).pullback (fun s => ⟨s,rfl⟩)

theorem cong {f' : X → Y} (hf : Known ε ok enc f) (e : ∀ x, f x = f' x) :
    Known ε ok enc f' := funext e ▸ hf

theorem iff (hp : Known ε ok enc P) (e : ∀ x, P x ↔ Q x) :
    Known ε ok enc Q := hp.cong (fun x => propext (e x))

theorem map (hf : Known ε ok enc f) (k : Y → Z) :
    Known ε ok enc (fun x => k (f x)) := by
  intro S code a ha out h
  apply hf a ha out
  intro y
  exact (h (k y)).pullback (fun s : {s // f (a s) = y} => ⟨s.val,congrArg k s.property⟩)

theorem map₂ (hf : Known ε ok enc f) (hg : Known ε ok enc g) (k : Y → Z → W) :
    Known ε ok enc (fun x => k (f x) (g x)) := by
  intro S code a ha out h
  apply hf a ha out
  intro y
  apply hg (fun s : {s // f (a s) = y} => a s.val) (ha.pullback Subtype.val)
  intro z
  exact (h (k y z)).pullback (fun s : {s : {s // f (a s) = y} // g (a s.val) = z} =>
    ⟨s.val.val,congrArg₂ k s.val.property s.property⟩)

theorem and (hp : Known ε ok enc P) (hq : Known ε ok enc Q) :
    Known ε ok enc (fun x => P x ∧ Q x) := hp.map₂ hq And

theorem or (hp : Known ε ok enc P) (hq : Known ε ok enc Q) :
    Known ε ok enc (fun x => P x ∨ Q x) := hp.map₂ hq Or

theorem imp (hp : Known ε ok enc P) (hq : Known ε ok enc Q) :
    Known ε ok enc (fun x => P x → Q x) := hp.map₂ hq (fun p q => p → q)

theorem not (hp : Known ε ok enc P) :
    Known ε ok enc (fun x => ¬ P x) := hp.map Not

theorem eq {f' : X → Y} (hf : Known ε ok enc f) (hf' : Known ε ok enc f') :
    Known ε ok enc (fun x => f x = f' x) := hf.map₂ hf' Eq

theorem all [Fintype Y] {p : X → Y → Prop} (h : ∀ i, Known ε ok enc (fun x => p x i)) :
    Known ε ok enc (fun x => ∀ i, p x i) := by
  classical
  have aux (s : Finset Y) : Known ε ok enc (fun x => ∀ i ∈ s, p x i) := by
    induction s using Finset.induction_on with
    | empty => simpa using const (ε := ε) (ok := ok) enc True
    | @insert i s _ ih =>
      apply ((h i).and ih).iff
      intro x
      simp
  simpa only [Finset.mem_univ,forall_true_left] using aux Finset.univ

theorem branch (hf : Known ε ok enc f) (k : Y → X → Word)
    (h : ∀ y, Builds ε ok enc (k y)) :
    Builds ε ok enc (fun x => k (f x) x) := by
  apply hf.casesOn
  intro y
  apply ((h y).pullback Subtype.val).congr
  intro s
  rw [s.property]

theorem output (hf : Known ε ok enc f) (k : Y → Word) :
    Builds ε ok enc (fun x => k (f x)) := hf.branch (fun y _ => k y) (fun _ => .const _ _)

theorem number (hf : Known ε ok enc f) (k : Y → ℕ) :
    Unary ε ok enc (fun x => k (f x)) := hf.output (fun y => unary (k y))

theorem select [∀ x, Decidable (P x)] {u v : X → Word}
    (hp : Known ε ok enc P) (hu : Builds ε ok enc u) (hv : Builds ε ok enc v) :
    Builds ε ok enc (fun x => if P x then u x else v x) := by
  apply hp.casesOn
  intro y
  by_cases h : y
  · apply (hu.pullback Subtype.val).congr
    intro s
    rw [ite_eq_left (show P s.val by rwa [s.property])]
  · apply (hv.pullback Subtype.val).congr
    intro s
    rw [ite_eq_right (show ¬ P s.val by rwa [s.property])]

theorem choose [∀ x, Decidable (P x)] {u v : X → ℕ}
    (hp : Known ε ok enc P) (hu : Unary ε ok enc u) (hv : Unary ε ok enc v) :
    Unary ε ok enc (fun x => if P x then u x else v x) := by
  apply (hp.select hu hv).congr
  intro x
  dsimp only
  split <;> rfl

end Known

variable {f : X → Word} {n m : X → ℕ}
theorem Builds.head (hf : Builds ε ok enc f) :
    Known ε ok enc (fun x => (f x).head?) := by
  intro S code a ha out h
  exact (ha.compose (hf.pullback a)).casesOn h

theorem Builds.get (hf : Builds ε ok enc f) (hn : Unary ε ok enc n) :
    Known ε ok enc (fun x => (f x)[n x]?) := by
  apply (hf.drop hn).head.cong
  intro x
  simp

namespace Unary

theorem zero (hn : Unary ε ok enc n) :
    Known ε ok enc (fun x => n x = 0) := by
  apply ((Builds.head hn).map (fun b => b = none)).iff
  intro x
  simp [unary]

theorem le (hn : Unary ε ok enc n) (hm : Unary ε ok enc m) :
    Known ε ok enc (fun x => n x ≤ m x) :=
  (hn.sub hm).zero.iff (fun _ => Nat.sub_eq_zero_iff_le)

theorem lt (hn : Unary ε ok enc n) (hm : Unary ε ok enc m) :
    Known ε ok enc (fun x => n x < m x) :=
  (hm.le hn).not.iff (fun _ => not_le)

theorem eq (hn : Unary ε ok enc n) (hm : Unary ε ok enc m) :
    Known ε ok enc (fun x => n x = m x) :=
  ((hn.le hm).and (hm.le hn)).iff (fun _ => le_antisymm_iff.symm)

end Unary
end Holant.Oracle
