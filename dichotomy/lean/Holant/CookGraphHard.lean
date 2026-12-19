import Holant.CookGraph

/-! Construction and decoding are compiled in the binary multi-stack model.
The proof uses one legal query per instance of a given verifier. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.MultiGraph
open Oracle Encoding
open scoped Classical

variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word} {t : X → Task}

theorem build (h : Explicit ε ok enc t) :
    Builds ε ok enc (fun x => encode (cloned (t x))) := by
  have e := h.square (fun x i j => unary ((cloned (t x)).edge i j)) (by
    intro Y code a i j ha hi hj
    have n : Unary ε ok code (fun y => (t (a y)).n) := ha.compose (h.vertices.pullback a)
    have p := (hi.eq hj).iff (Q := fun y => i y = j y) (fun _ => Fin.ext_iff.symm)
    have b := h.forbidden a i j ha hi hj
    exact (n.add (.const _ 1)).mul ((p.choose (.const _ 1) (.const _ 0)).add
      (b.choose n (.const _ 0))))
  exact Builds.field h.vertices e

theorem solve (h : Explicit true (Matches encode target) enc t) :
    Builds true (Matches encode target) enc (fun x => (t x).eval.bits) := by
  have n := h.vertices
  have d := n.add (.const _ 1)
  have sz := (d.mul ((n.add (n.mul (n.mul n))).add (.const _ 1))).size
  have q := Builds.query (code := encode) (answer := target) (fun x => cloned (t x))
    (build h) (sz.smaller (fun _ => output_size _))
  exact (Builds.bits_window (n := fun x => (cloned (t x)).Z matrix) q
    (d.mul h.request) d).congr (fun _ => congrArg Nat.bits (extract _))

theorem hard : Hard encode target :=
  Task.hard_of_program (has_completion_iff.mpr (fun _ _ h => congrArg _ (injective h)))
    (fun v => solve (Tableau.explicit v))

end Holant.Cook.MultiGraph
