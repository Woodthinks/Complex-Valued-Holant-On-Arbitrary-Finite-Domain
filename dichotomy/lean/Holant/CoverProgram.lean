import Holant.CoverEncoding
import Holant.MachineArithmetic
import Holant.Dichotomy

/-! Every cover family with polynomial-time order and permutation entries
has a uniform bit program for the actual oracle queries in HardRestriction.
There is no external graph relabeling or unit-cost indexing operation. -/

set_option autoImplicit false
namespace Holant
open Oracle Encoding

variable {X D : Type} {F : Alphabet D} {enc : X → Word} {ε : Bool} {ok : Answer → Prop}

namespace Encoding

theorem build_slot {s p q : X → ℕ} (hs : Unary ε ok enc s) (hp : Unary ε ok enc p)
    (hq : Unary ε ok enc q) {e : ℕ} (t : (Fin e × Bool) ⊕ Port) :
    Builds ε ok enc (fun x => sheetSlot (s x) (p x) (q x) t) := by
  rcases t with ⟨i,b⟩ | ⟨a,b⟩
  · exact (Builds.const enc [b]).append
      (Unary.add (Unary.const enc i.val) (Unary.mul (Unary.const enc (e + 2)) hs))
  · have hr : Unary ε ok enc (fun x => if b then if a then q x else p x else s x) := by
      cases a <;> cases b
      · exact hs
      · exact hp
      · exact hs
      · exact hq
    exact (Builds.const enc [b]).append
      (Unary.add (Unary.const enc (e + a.toNat)) (Unary.mul (Unary.const enc (e + 2)) hr))

theorem build_payload (G : Gadget F) {s p q : X → ℕ} (hs : Unary ε ok enc s)
    (hp : Unary ε ok enc p) (hq : Unary ε ok enc q) :
    Builds ε ok enc (fun x => payload G (s x) (p x) (q x)) :=
  Builds.vectorize _ (fun v => Builds.vectorize _ fun j =>
    build_slot hs hp hq (G.graph.pin ⟨v,j⟩))

end Encoding

structure CoverFamily (ε : Bool) (ok : Answer → Prop) (enc : X → Word) (c : X → Cover) : Prop where
  order : Unary ε ok enc (fun x => (c x).n)
  first : Unary ε ok (atIndex enc (fun x => (c x).n)) (fun a => ((c a.1).π a.2).val)
  second : Unary ε ok (atIndex enc (fun x => (c x).n)) (fun a => ((c a.1).η a.2).val)

namespace CoverFamily
variable {c : X → Cover}

theorem query_code (h : CoverFamily ε ok enc c) (G : Gadget F) :
    Builds ε ok enc (fun x => onCover G (c x)) := by
  have hp := Builds.collect
    (n := fun x => (c x).n)
    (fun x i => payload G i.val ((c x).π i).val ((c x).η i).val)
    h.order (build_payload G (Unary.index _ _) h.first h.second)
  have hm := Unary.mul h.order (Unary.const enc G.vertices)
  have he := Unary.mul h.order (Unary.const enc (G.edges+2))
  have labels := h.order.repeatWith (Builds.const enc (sheetLabels G))
  refine (labels.append ((Builds.const enc [false]).append (hm.field (he.field hp)))).congr ?_
  intro x
  unfold onCover
  rw [input_cover]
  simp [unary]

end CoverFamily
end Holant
