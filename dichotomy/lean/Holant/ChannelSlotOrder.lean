import Holant.ChannelSlot

/-!
# Permutations and typed closure on active wires

An order witness transports both the port permutation and its isometric
inclusion. Swaps and reassociations generate precisely the permitted
reindexings in the typed construction.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Register

open Matrix Interpolation Cook.Directed Mixing
open scoped Kronecker

variable {C D X Y Z U : Type} {A : Bundle C}

namespace Slot

def Order (p : Slot C D X) (q : Slot C D Y) (e : X ≃ Y) : Prop :=
  ∃ f : p.Y ≃ q.Y, Placement.Order p.loc q.loc f ∧
    ∀ y x, p.inc y x = q.inc (f y) (e x)

variable {p : Slot C D X} {q : Slot C D Y} {r : Slot C D Z} {s : Slot C D U}
  {e : X ≃ Y} {g : Z ≃ U}

theorem Order.inverse (h : p.Order q e) : q.Order p e.symm := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨f.symm,hf.inverse,fun y x => ?_⟩
  rw [he,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem Order.seq {t : Y ≃ Z} (h : p.Order q e) (k : q.Order r t) :
    p.Order r (e.trans t) := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨d,hd,ht⟩ := k
  exact ⟨f.trans d,hf.seq hd,fun y x => (he y x).trans (ht _ _)⟩

theorem Order.parallel (h : p.Order q e) (k : r.Order s g) :
    (p.pair r).Order (q.pair s) (e.prodCongr g) := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨d,hd,ht⟩ := k
  exact ⟨f.prodCongr d,hf.parallel hd,fun y x => congrArg₂ (· * ·)
    (he y.1 x.1) (ht y.2 x.2)⟩

theorem Order.move [Fintype C] [DecidableEq C] [Fintype D] {S : Set (Gate A D)}
    (h : p.Order q e) {M : Op Y} (hm : M ∈ q.gates S) : M.submatrix e e ∈ p.gates S := by
  let _ := p.fin
  let _ := q.fin
  obtain ⟨f,hf,he⟩ := h
  have hi : p.inc = q.inc.submatrix f e := Matrix.ext he
  change p.loc.Allows S (expand p.inc (M.submatrix e e))
  rw [expand,hi,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]
  exact hf.move hm

variable {ι : Type} {β : ι → Type} (b : ∀ i, Slot C D (β i))

def fold : {X : Type} → Tag β X → Slot C D X
  | _,.atom i => b i
  | _,.pair a c => (fold a).pair (fold c)

theorem arrange {a : Tag β X} {c : Tag β Y} (h : Arrange a c e) :
    Order (fold b a) (fold b c) e := by
  induction h with
  | same _ => exact ⟨Equiv.refl _,⟨fun _ => Equiv.refl _,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  | swap _ _ => exact ⟨Equiv.prodComm _ _,⟨fun _ => Equiv.sumComm _ _,fun _ _ => rfl⟩,
      fun _ _ => mul_comm _ _⟩
  | assoc _ _ _ => exact ⟨Equiv.prodAssoc _ _ _,⟨fun _ => (Equiv.sumAssoc _ _ _).symm,
      fun _ _ => rfl⟩,fun _ _ => mul_assoc _ _ _⟩
  | inverse _ ih => exact ih.inverse
  | seq _ _ ih jh => exact ih.seq jh
  | parallel _ _ ih jh => exact ih.parallel jh

variable [Fintype C] [DecidableEq C] [Fintype D] {S : Set (Gate A D)}
variable (hb : ∀ i, (b i).Valid S) (ha : ∀ T ∈ S, OpenCone S A Tᴴ)

include hb in
theorem fold_valid (a : Tag β X) : (fold b a).Valid S := by
  induction a with
  | atom i => exact hb i
  | pair _ _ ih jh => exact ih.paired jh

def returns : TypedReturns β where
  gates a := (fold b a).gates S
  one := (fold_valid b hb _).one
  mul _ hm _ hn := (fold_valid b hb _).mul hm hn
  adj _ hm := adj hm ha
  pair _ hm _ hn := tensor hm hn
  trace _ hm := (fold_valid b hb _).trace hm
  order e _ hm := (arrange b e).move hm

theorem returns_closed : (returns b hb ha).Closed := fun _ _ h => closed h

end Slot

end Holant.Channel.Register
