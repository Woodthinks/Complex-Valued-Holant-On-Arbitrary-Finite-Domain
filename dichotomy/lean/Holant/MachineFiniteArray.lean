import Holant.MachineWeights
import Holant.MachineDivision

/-!
# Finite control on varying sums and products

A family of arrays with bounded length and bounded entries can be
dispatched in finite control. The index and element types of the
arrays need not be shared between the branches.
-/

set_option autoImplicit false
namespace Holant.Oracle
variable {X A B : Type} {enc : X → Word} {n : X → ℕ} {a : ℕ}

theorem Unary.limited (h : Counts enc n) (bound : ∀ x, n x ≤ a) :
    Known false (fun _ => True) enc n :=
  (Unary.asFin (b := a+1) (f := fun x => ⟨n x,Nat.lt_succ_of_le (bound x)⟩) h).map Fin.val

namespace Known
variable {f : X → A} {g : X → B}

theorem determines (h : Known false (fun _ => True) enc f)
    (rel : ∀ x y, f x = f y → g x = g y) :
    Known false (fun _ => True) enc g := by
  classical
  intro S code r hr out k
  apply h r hr out
  intro a
  by_cases ha : ∃ x, f x = a
  · obtain ⟨x,hx⟩ := ha
    exact (k (g x)).pullback fun y : {s // f (r s) = a} =>
      ⟨y.val,rel _ _ (y.property.trans hx.symm)⟩
  · apply (Builds.const _ []).congr
    exact fun y => (ha ⟨r y.val,y.property⟩).elim

theorem tuple [Fintype A] {E : A → Type} {t : X → ∀ j, E j}
    (h : ∀ j, Known false (fun _ => True) enc (fun x => t x j)) :
    Known false (fun _ => True) enc t := by
  classical
  intro S code r hr out k
  suffices ∀ s : Finset A, ∀ b : ∀ i, E i,
      Builds false (fun _ => True)
        (fun x : {x // ∀ i, i ∉ s → t (r x) i = b i} => code x.val)
        (fun x => out x.val) by
    cases isEmpty_or_nonempty S with
    | inl e => exact (Builds.const _ []).congr (fun x => isEmptyElim x)
    | inr e =>
      obtain ⟨x⟩ := e
      exact (this Finset.univ (t (r x))).pullback fun z =>
        ⟨z,fun i hi => (hi (Finset.mem_univ _)).elim⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro b
    exact (k b).pullback fun z : {x // ∀ i, i ∉ (∅ : Finset A) → t (r x) i = b i} =>
      ⟨z.val,funext fun i => z.property i (by simp)⟩
  | @insert i s _ ih =>
    intro b
    let R := {x // ∀ j, j ∉ insert i s → t (r x) j = b j}
    apply (h i) (fun z : R => r z.val) (hr.pullback Subtype.val)
    intro v
    refine (ih (Function.update b i v)).pullback fun z : {z : R // t (r z.val) i = v} =>
      ⟨z.val.val,fun j hj => ?_⟩
    by_cases e : j = i
    · subst j; simpa using z.property
    rw [Function.update_of_ne e]
    exact z.val.property j (by simp [e,hj])

end Known
end Holant.Oracle
