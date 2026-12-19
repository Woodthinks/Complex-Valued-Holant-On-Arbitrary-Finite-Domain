import Holant.MachineFork
import Holant.MachineUntil

/-! Uniform greedy extension of an agreement set, with failures. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Transitions ClassicalSum Learning Encoding

theorem grow_append {ι E : Type} {D : ι → Type} [DecidableEq ι]
    (Q : Learning.Oracle E D) (i : ι) (a b : D i)
    (v : Pair D) (l t : List ι) :
    grow Q i a b v (l ++ t) = (grow Q i a b v l).bind (fun p => grow Q i a b p t) := by
  induction l generalizing v with
  | nil => rfl
  | cons j l ih =>
    simp only [List.cons_append,grow]
    split
    · exact ih _
    · cases agreePair Q (insert j v.fixed) i a b with
      | error _ => rfl
      | ok u => exact ih _

theorem grow_next {ι E : Type} {D : ι → Type} [DecidableEq ι]
    (Q : Learning.Oracle E D) (i : ι) (a b : D i) (v : Pair D)
    (l : List ι) (k : ℕ) (h : k < l.length) :
    grow Q i a b v (l.take (k+1)) =
    (grow Q i a b v (l.take k)).bind (fun p => grow Q i a b p [l[k]]) := by
  rw [← List.take_concat_get' _ _ h, grow_append]

variable {X : Type} {enc : X → Word} {S : X → Schema} {d : ℕ}
variable {E : X → Type} {e : ∀ x, E x → Word} {Q : ∀ x, Learning.Oracle (E x) (S x).D}

theorem Callable.grow (h : Callable enc S e Q) (g : Catalogued enc S d)
    {i : ∀ x, (S x).I} {a b : ∀ x, (S x).D (i x)} {v : ∀ x, Pair (S x).D}
    (hi : Tape enc (fun x => (S x).name) i)
    (ha : Tape enc (fun x => (S x).letter (i x)) a)
    (hb : Tape enc (fun x => (S x).letter (i x)) b)
    (hv : Tape enc (fun x => (S x).witness) v) :
    Tape enc (fun x => Tape.err (e x) (S x).witness) (fun x =>
      Learning.grow (Q x) (i x) (a x) (b x) (v x) (S x).L.indices) := by
  let state := fun x k =>
    Learning.grow (Q x) (i x) (a x) (b x) (v x) ((S x).L.indices.take k)
  have span := (g.card.size.mul (.const _ (2*1+1))).field (g.span.field g.span)
  refine (Tape.scanExcept state g.indices.count (hv.ok _) ?_ ?_ span ?_).cong
    (fun x => by simp [state])
  · intro x k hk u he
    unfold state at he ⊢
    rw [grow_next _ _ _ _ _ _ _ hk,he]
    rfl
  · intro Y code r k t hk hr ht hw he
    have j := (g.indices.read r hr).getElem ht hk
    have f := g.read r hr
    have t' := hi.read r hr
    have z := (h.read r hr).fork f (f.insert hw.fixed j) t' (ha.read r hr) (hb.read r hr)
    have w := z.bind (c := fun y => (S (r y)).witness)
      (f := fun y a => Except.ok (a.getD (t y)))
      (fun q _ hq hs => (hs.getD (hw.read q hq)).ok _)
    apply (Tape.choose (j.eq t' (fun _ => Schema.unique _)) (hw.ok _) w).cong
    intro y
    unfold state at he ⊢
    rw [grow_next _ _ _ _ _ _ _ (hk y),he]
    simp only [Except.bind,Learning.grow]
  · intro x k _ w _
    rw [Schema.witness,push_length,push_length]
    have t : ((S x).subset w.fixed).length ≤ Fintype.card (S x).I * (2*1+1) :=
      vector_size _ (fun _ => le_rfl)
    have a := (S x).row_bound (g.narrow x) w.u
    have b := (S x).row_bound (g.narrow x) w.v
    simp only [fieldSize,Schema.span]
    omega

end Holant.Oracle
