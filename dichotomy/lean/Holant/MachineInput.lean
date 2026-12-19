import Holant.MachineScan
import Holant.Size

/-!
# Reading an ordered Holant instance

A pass over the header discards one vertex record at a time. After
the final record it keeps the vertex and edge counts together with
the incidence table. The same scan stopped at a specified vertex
yields its label.
-/

set_option autoImplicit false
namespace Holant.Oracle.Header
open Encoding

variable {k : ℕ}

def front (a : Word) : List (Option (Fin k)) → Word
  | [] => a
  | l::_ => label l

def rest (a b : Word) : List (Option (Fin k)) → Word
  | [] => b
  | _::ls => header ls (push a b)

theorem peel (a b : Word) (ls : List (Option (Fin k))) :
    (header ls (push a b)).drop 1 = push (front a ls) (rest a b ls) := by
  cases ls <;> rfl

theorem advance (a b : Word) (ls : List (Option (Fin k))) :
    (if (header ls (push a b)).head? = some true then rest a b ls else header ls (push a b)) =
      header (ls.drop 1) (push a b) := by
  cases ls <;> rfl

theorem size (a : Word) (ls : List (Option (Fin k))) (i : ℕ) :
    (header (ls.drop i) a).length ≤ (header ls a).length := by
  induction i generalizing ls with
  | zero => simp
  | succ n ih =>
    cases ls with
    | nil => simp
    | cons l ls =>
      rw [List.drop_succ_cons]
      refine (ih ls).trans ?_
      simp only [header,List.length_cons,push_length]
      omega

variable {X D : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word}
variable {a b : X → Word} {ls : X → List (Option (Fin k))} {n : X → ℕ}

theorem skip (h : Builds ε ok enc (fun x => header (ls x) (push (a x) (b x))))
    (hn : Unary ε ok enc n) :
    Builds ε ok enc (fun x => header ((ls x).drop (n x)) (push (a x) (b x))) := by
  apply Builds.scan (fun x t => header ((ls x).drop t) (push (a x) (b x))) hn
    (h.congr (fun _ => by rw [List.drop_zero])) ?_ h.length
    (fun x i _ => size _ _ _)
  intro Y code u j _ _ _ hs
  let l := fun y => (ls (u y)).drop (j y)
  have q : Builds ε ok code (fun y => push (front (a (u y)) (l y))
      (rest (a (u y)) (b (u y)) (l y))) :=
    (hs.drop (.const _ 1)).congr (fun y => peel _ _ _)
  apply ((hs.head.map (· = some true)).select q.snd hs).congr
  intro y
  exact (advance _ _ (l y)).trans (by rw [show l y = (ls (u y)).drop (j y) by rfl,List.drop_drop])

variable {F : Alphabet D} {G : X → Instance F}

theorem body (h : Builds ε ok enc (fun x => input (G x))) :
    Builds ε ok enc (fun x => push (unary (G x).vertices)
      (push (unary (G x).edges) (rows F (G x).graph))) := by
  let u := skip (ls := fun x => List.ofFn (G x).graph.label)
    (a := fun x => unary (G x).vertices)
    (b := fun x => push (unary (G x).edges) (rows F (G x).graph)) h (Unary.length h)
  apply (u.drop (.const _ 1)).congr
  intro x
  have le : (List.ofFn (G x).graph.label).length ≤ (input (G x)).length :=
    (by rw [List.length_ofFn]; exact (Nat.le_add_right _ _).trans (size_le (G x)))
  rw [List.drop_of_length_le le]
  rfl

theorem vertices (h : Builds ε ok enc (fun x => input (G x))) :
    Unary ε ok enc (fun x => (G x).vertices) := (body h).fst

theorem edges (h : Builds ε ok enc (fun x => input (G x))) :
    Unary ε ok enc (fun x => (G x).edges) := (body h).snd.fst

theorem diagramSize (h : Builds ε ok enc (fun x => input (G x))) :
    Unary ε ok enc (fun x => (G x).size) := (vertices h).add (edges h)

end Holant.Oracle.Header
