import Holant.SealGadgetBlock

/-! Sealing an ordinary four-port gadget adds two colors to its internal
edges. The resulting instance has the original ordered vertices. On every
representative, closing the old colors preserves all two-loop cover values. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Many
namespace SealPorts

variable {D : Type} {F : Alphabet D} (g : Gadget F)

private def numbering : Fin g.edges ⊕ Bool ≃ Fin (g.edges + 2) :=
  (Equiv.sumCongr (Equiv.refl _) Diagram.loopNo).trans finSumFinEquiv

private def joined : Instance F where
  vertices := g.vertices
  edges := g.edges + 2
  graph := {
    label := g.graph.label
    pin := g.graph.pin.trans
      ((Equiv.sumProdDistrib (Fin g.edges) Bool Bool).symm.trans
        (((numbering g).prodCongr (Equiv.refl Bool)).trans (Equiv.sumEmpty _ _).symm))
  }

private theorem port_value {E C : Type} (q : E ⊕ Bool ≃ C)
    (z : E → D) (t : Port → D) (u : (E × Bool) ⊕ Port) :
    (let p := (Equiv.sumProdDistrib E Bool Bool).symm u
     if p.2 then assemble q z (t (false,true),t (true,true)) (q p.1)
     else assemble q z (t (false,false),t (true,false)) (q p.1)) =
       Sum.elim (fun a : E × Bool => z a.1) t u := by
  rcases u with ⟨e,_|_⟩ | ⟨(_|_),(_|_)⟩ <;> simp [assemble]

variable [Fintype D] [DecidableEq D]

private theorem read_gadget :
    fourOfGate (closeInternal (numbering g) (network (joined g))) = g.eval := by
  funext t
  change (∑ z : Fin g.edges → D, network (joined g)
    (assemble (numbering g) z (t (false,false),t (true,false)))
    (assemble (numbering g) z (t (false,true),t (true,true)))) = _
  rw [Diagram.eval,Wiring.eval]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [network_entry,Wiring.term]
  refine Finset.prod_congr rfl fun v _ => ?_
  apply congrArg (F.table (g.graph.label v))
  funext i
  exact port_value (numbering g) z t (g.graph.pin ⟨v,i⟩)

end SealPorts

open SealPorts

/-- Seal the two loops once, independently of the representative. Tracing
the old colors gives an allowed operator with the original cover values. -/
theorem seal_gadget {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {F : Alphabet D}
    (g : Gadget F) :
    ∃ (G : Instance F) (e : Bool ↪ Color G),
      G.vertices = g.vertices ∧ G.edges = g.edges + 2 ∧ ∀ R : Representative G,
      ∃ M : Channel.Op (D × D),
        ((spot D (e false,false)).pair (spot D (e true,false))).Allows (start R.val) M ∧
        (R.val = 0 → M = 0) ∧ ∀ b : Cover, b.value (fourOfGate M) = b.value g.eval := by
  let G := joined g
  let q : Fin g.edges ⊕ Bool ≃ Color G := numbering g
  refine ⟨G,boundaryColors q,rfl,rfl,fun R =>
    ⟨closeInternal q R.val,allows_close q R.val,?_,?_⟩⟩
  · intro h
    rw [h,close_zero]
  · intro b
    calc
      b.value (fourOfGate (closeInternal q R.val)) = (liftCover q b).value R.val :=
        closing_value q R.val b
      _ = (liftCover q b).value (network G) := closure_value R.limit _
      _ = b.value (fourOfGate (closeInternal q (network G))) :=
        (closing_value q (network G) b).symm
      _ = b.value g.eval := congrArg b.value (read_gadget g)

end Holant.Many
