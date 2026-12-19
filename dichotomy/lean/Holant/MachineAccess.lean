import Holant.MachineScan

/-! Random access to a vector of records of data-dependent lengths.
The records are self-delimiting. Only the ordinal of the requested
entry has to be given in unary. -/

set_option autoImplicit false
namespace Holant.Oracle
open Encoding

theorem pack_get (l : List Word) {i : ℕ} (hi : i < l.length) :
    pack (l.drop i) = push l[i] (pack (l.drop (i+1))) := by
  rw [List.drop_eq_getElem_cons hi]
  rfl

theorem pack_tail_length (l : List Word) (i : ℕ) :
    (pack (l.drop i)).length ≤ (pack l).length := by
  induction i generalizing l with
  | zero => simp
  | succ i ih =>
    cases l with
    | nil => simp
    | cons w ws =>
      rw [List.drop_succ_cons,pack,push_length]
      exact (ih ws).trans (Nat.le_add_left _ _)

variable {X : Type} {ε : Bool} {ok : Answer → Prop}
variable {enc : X → Word} {l : X → List Word} {i n : X → ℕ}

theorem Builds.dropPacked (h : Builds ε ok enc (fun x => pack (l x))) (hi : Unary ε ok enc i)
    (le : ∀ x, i x ≤ (l x).length) :
    Builds ε ok enc (fun x => pack ((l x).drop (i x))) := by
  apply Builds.scan (fun x t => pack ((l x).drop t)) hi
    (h.congr (fun _ => by rw [List.drop_zero])) ?_ h.length (fun x t _ => pack_tail_length _ _)
  intro Y code u j hj _ _ hs
  have lt (y : Y) := (hj y).trans_le (le (u y))
  have g : Builds ε ok code (fun y => push ((l (u y))[j y]'(lt y))
      (pack ((l (u y)).drop (j y+1)))) := hs.congr (fun y => pack_get _ (lt y))
  exact g.snd

theorem Builds.getPacked (h : Builds ε ok enc (fun x => pack (l x))) (hi : Unary ε ok enc i)
    (lt : ∀ x, i x < (l x).length) :
    Builds ε ok enc (fun x => (l x)[i x]'(lt x)) := by
  have e := h.dropPacked hi (fun x => (lt x).le)
  have g : Builds ε ok enc (fun x => push ((l x)[i x]'(lt x)) (pack ((l x).drop (i x+1)))) :=
    e.congr (fun x => pack_get _ (lt x))
  exact g.fst

theorem Builds.atPosition (f : (x : X) → Fin (n x) → Word)
    (h : Builds ε ok enc (fun x => vector (f x))) (j : ∀ x, Fin (n x))
    (hj : Unary ε ok enc (fun x => (j x).val)) :
    Builds ε ok enc (fun x => f x (j x)) := by
  have e : Builds ε ok enc (fun x => pack (List.ofFn (f x))) := h
  apply (e.getPacked hj (fun x => by rw [List.length_ofFn]; exact (j x).isLt)).congr
  intro x
  simp

theorem Builds.cases (p : X → Prop) (h : Known ε ok enc p) {f : X → Word}
    (yes : Builds ε ok (fun x : {x // p x} => enc x.val) (fun x => f x.val))
    (no : Builds ε ok (fun x : {x // ¬p x} => enc x.val) (fun x => f x.val)) :
    Builds ε ok enc f := by
  apply h.casesOn
  intro q
  by_cases hq : q
  · exact yes.pullback (fun x : {x // p x = q} => ⟨x.val,Eq.mpr x.property hq⟩)
  · exact no.pullback (fun x : {x // p x = q} => ⟨x.val,fun e => hq (Eq.mp x.property e)⟩)

theorem Known.cases {A : Type} (p : X → Prop) (h : Known ε ok enc p) {f : X → A}
    (yes : Known ε ok (fun x : {x // p x} => enc x.val) (fun x => f x.val))
    (no : Known ε ok (fun x : {x // ¬p x} => enc x.val) (fun x => f x.val)) :
    Known ε ok enc f := by
  intro S code a ha out k
  apply Builds.cases (fun s => p (a s)) (h.read a ha)
  · apply yes (fun s : {s // p (a s)} => ⟨a s.val,s.property⟩) (ha.pullback Subtype.val)
    intro i
    exact (k i).pullback (fun z : {s : {s // p (a s)} // f (a s.val) = i} => ⟨z.val.val,z.property⟩)
  · apply no (fun s : {s // ¬p (a s)} => ⟨a s.val,s.property⟩) (ha.pullback Subtype.val)
    intro i
    exact (k i).pullback (fun z : {s : {s // ¬p (a s)} // f (a s.val) = i} => ⟨z.val.val,z.property⟩)

end Holant.Oracle
