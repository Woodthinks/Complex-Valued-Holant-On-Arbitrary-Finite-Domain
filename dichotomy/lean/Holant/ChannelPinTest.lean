import Holant.ChannelPinProduct
import Holant.ChannelPinTrace

/-!
# A doubled ordinary test in the physical cone

The original pin bijection carries the local site records to a boundary
and two copies of the internal edge set. The typing condition gives
opposite variances on those copies, so the doubled trace applies.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Pins

open Matrix Cook.Directed Cook.Directed.Bundle
open scoped Kronecker

variable {D I J F X Y : Type}

variable [Fintype D] [DecidableEq D] {T : Four D}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [Fintype D] [DecidableEq D] in
theorem same (P : Placement Bool D X) : Placement.Order P P (Equiv.refl _) :=
  ⟨fun _ => Equiv.refl _,fun _ _ => rfl⟩

theorem Allowed.close {p : I → Port} {q : J → Port} {f : (I ⊕ J ⊕ J → D) → ℂ}
    (h : Allowed T (Sum.elim p (Sum.elim q (Directed.opposite ∘ q))) f) :
    Allowed T p (fun x => ∑ z : J → D, f (Sum.elim x (Sum.elim z z))) := by
  have a := ((same (site D q)).parallel (dual D q)).seq (sum_order D q (Directed.opposite ∘ q))
  have b := ((same (site D p)).parallel a).seq (sum_order D p _)
  exact contract (P := site D p) (Q := site D q)
    (f := fun x => f (Sum.elim x.1 (Sum.elim x.2.1 x.2.2)))
    (b.move (M := gram f) (S := start T) h)

def unpack (E F : Type) : E × Bool ⊕ F ≃ F ⊕ E ⊕ E where
  toFun
    | .inl (e,false) => .inr (.inl e)
    | .inl (e,true) => .inr (.inr e)
    | .inr i => .inl i
  invFun
    | .inl i => .inr i
    | .inr (.inl e) => .inl (e,false)
    | .inr (.inr e) => .inl (e,true)
  left_inv := by rintro (⟨_,_|_⟩|_) <;> rfl
  right_inv := by rintro (_|_|_) <;> rfl

omit [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem unpack_value (x : I → D) (z : J → D) (i : J × Bool ⊕ I) :
    Sum.elim x (Sum.elim z z) (unpack J I i) = Sum.elim (fun e : J × Bool => z e.1) x i := by
  rcases i with ⟨_,_|_⟩|_ <;> rfl

variable {a b c : ℕ} (g : Directed.Test a b c)

def outside (i : Directed.Ends a b c) :=
  colors g.graph.label (g.graph.pin.symm (.inr i))

def inside (i : Fin g.edges) :=
  colors g.graph.label (g.graph.pin.symm (.inl (i,false)))

theorem assignment (i : Flags g.graph.label) :
    Sum.elim (outside g) (Sum.elim (inside g) (Directed.opposite ∘ inside g))
      (unpack _ _ (g.graph.pin i)) = colors g.graph.label i := by
  obtain ⟨j,rfl⟩ := g.graph.pin.symm.surjective i
  rw [Equiv.apply_symm_apply]
  rcases j with ⟨e,_|_⟩|i
  · rfl
  · change Directed.opposite (colors g.graph.label (g.graph.pin.symm (.inl (e,false)))) =
      colors g.graph.label (g.graph.pin.symm (.inl (e,true)))
    have h : colors g.graph.label (g.graph.pin.symm (.inl (e,false))) =
        Directed.opposite (colors g.graph.label (g.graph.pin.symm (.inl (e,true)))) := g.typed e
    rw [h,Directed.opposite,Directed.opposite,Bool.not_not]
  · rfl

theorem test_value [Nonempty D] (hb : Directed.Balanced T) :
    Allowed T (outside g) (g.graph.eval (Directed.weight T)) := by
  have h := ((vertices hb g.graph.label).rename _
    (g.graph.pin.trans (unpack _ _)) (assignment g)).close
  convert h using 1
  funext x
  refine Finset.sum_congr rfl fun z _ => ?_
  refine Finset.prod_congr rfl fun v _ => congrArg (Directed.weight T (g.graph.label v)) ?_
  funext i
  exact (unpack_value x z (g.graph.pin ⟨v,i⟩)).symm

end Holant.Channel.Pins
