import Holant.ClassicalEnvelope
import Holant.ClassicalDirections
import Holant.ClassicalLayout

/-!
# From ordinary classical tests to the family used by the evaluator

A cross contraction uses the first table with conjugation, the second
unchanged, and a common tuple of summation labels. The vacated positions
remain free. With this construction no initial test on deformations or
on limiting tables is required.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.ClassicalSum

open scoped Classical
open Layout

attribute [local instance] tupleSort Family.tupleEq

variable {σ I J : Type} {D : σ → Type} [∀ t, Fintype (D t)]

structure Ordinary (D : σ → Type) [∀ t, Fintype (D t)] extends Tables ℂ D where
  conjugate : ∀ {I : Type} [Fintype I] {s : I → σ} {f}, has s f →
    has s (fun x => star (f x))
  test : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {s : I → σ} {t : J → σ} {f}, has (Sum.elim s t) f →
    Gram.Test (fun x y => f (pair (s := s) (t := t) x y))

namespace Ordinary

variable (T : Ordinary D) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {s : I → σ} {t : J → σ} {f g : Tuple D (Sum.elim s t) → ℂ}

theorem eliminate_has {w : Tuple D s → ℂ} (hw : T.has s w) (is : List I) :
    T.has s (eliminate w is) := by
  induction is with
  | nil => exact hw
  | cons i _ ih => exact T.sum ih i

omit [DecidableEq I] [DecidableEq J] in
theorem first_has (hf : T.has (Sum.elim s t) f) :
    T.has (sorts s t s) (fun x => f (pair (physical x) (lines x))) := by
  apply T.toTables.wired hf
    (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (fun x => pair (physical x) (lines x))
  · rintro (_|_) <;> rfl
  rintro _ (_|_) <;> rfl

omit [DecidableEq I] [DecidableEq J] in
theorem second_has (hg : T.has (Sum.elim s t) g) :
    T.has (sorts s t s) (fun x => g (pair (aux x) (lines x))) := by
  apply T.toTables.wired hg
    (Sum.elim (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inl)) (fun x => pair (aux x) (lines x))
  · rintro (_|_) <;> rfl
  rintro _ (_|_) <;> rfl

theorem cross_has (hf : T.has (Sum.elim s t) f) (hg : T.has (Sum.elim s t) g) :
    T.has (sorts s t s) (fun x => Polar.cross pair f g (physical x) (aux x)) := by
  have h := T.mul (T.second_has hg) (T.conjugate (T.first_has hf))
  let l := (Finset.univ (α := J)).toList
  have all : ∀ j, j ∈ l := by simp [l]
  apply Eq.mp _ (T.eliminate_has h (wires l))
  apply congrArg (T.has (sorts s t s))
  funext x
  rw [sum_wires x _ all]
  rfl

omit [DecidableEq I] [DecidableEq J] in
theorem regroup {r : States D s t s → ℂ} (hr : T.has (sorts s t s) r) :
    T.has (Sum.elim (Sum.elim s t) s)
      (fun y => r (labels (fst (fst y)) (snd (fst y)) (snd y))) := by
  apply T.toTables.wired hr (Sum.elim (Sum.inl ∘ Sum.inl)
    (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr))
    (fun y => labels (fst (fst y)) (snd (fst y)) (snd y))
  · rintro (_|_|_) <;> rfl
  rintro _ (_|_|_) <;> rfl

theorem powered (hf : T.has (Sum.elim s t) f) (hg : T.has (Sum.elim s t) g) :
    Powered (Polar.cross pair f g) := by
  intro n hn _
  apply Gram.test_of_split
  intro x y
  cases isEmpty_or_nonempty (Tuple D t) with
  | inl h =>
    right
    simp [gram,Polar.cross,zero_pow hn.ne']
  | inr h =>
    obtain ⟨z⟩ := h
    have ht := T.test (s := Sum.elim s t) (t := s)
      (T.toTables.powers (T.regroup (T.cross_has hf hg)) n)
    exact Gram.dichotomy ht (pair x z) (pair y z)

def family : Family D where
  toTables := T.toTables.envelope
  conjugate := fun h => Envelope.conjugated (fun _ k => T.conjugate k) h
  cone := fun h => T.toTables.envelope_closed h
  test := fun h => Polar.test_cone pair (fun _ hf _ hg => T.powered hf hg) h

end Ordinary

end Holant.ClassicalSum

