import Holant.CookStretch

/-! Uniform construction of path replacements in unary time indices. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Oracle
open scoped Classical

variable {C L H X : Type} {A : Bundle C} {ε : Bool} {ok : Answer → Prop} {enc : X → Word}

namespace Net
variable (G : Net A L) (k : ℕ) (a b : L → H) (c : C) (p : A.port c)
variable (i : Fin (G.n*(k+1)))

theorem next_number :
    ((G.stretch k a b).wire c (i,p)).1.val =
      let z := (layer G.n k).symm i
      if z.2.val < k then i.val+1 else (k+1)*((G.wire c (z.1,p)).1.val) := by
  obtain ⟨⟨u,v⟩,rfl⟩ := (layer G.n k).surjective i
  rw [wire_stretch,Equiv.symm_apply_apply]
  dsimp only
  split
  · rename_i h
    rw [finRotate_of_lt h]
    change v.val+1+(k+1)*u.val = v.val+(k+1)*u.val+1
    omega
  · exact Nat.zero_add _

theorem next_slot :
    ((G.stretch k a b).wire c (i,p)).2 =
      let z := (layer G.n k).symm i
      if z.2.val < k then p else (G.wire c (z.1,p)).2 := by
  obtain ⟨⟨u,v⟩,rfl⟩ := (layer G.n k).surjective i
  rw [wire_stretch,Equiv.symm_apply_apply]
  dsimp only
  split <;> rfl

end Net

theorem Available.stretch {G : X → Net A L} {k : X → ℕ}
    (h : Available ε ok enc G) (hk : Unary ε ok enc k) (a b : L → H) :
    Available ε ok enc (fun x => (G x).stretch (k x) a b) := by
  let n := fun x => (G x).n*(k x+1)
  let z := fun y : Range n => (Net.layer (G y.1).n (k y.1)).symm y.2
  have d := (hk.add (.const _ 1)).atBase n
  have cur := Unary.index (ε := ε) (ok := ok) enc n
  have i : Unary ε ok (atIndex enc n) (fun y => (z y).1.val) := cur.div d
  have test : Known ε ok (atIndex enc n) (fun y => (z y).2.val < k y.1) :=
    (cur.mod d).lt (hk.atBase n)
  have t := h.label Sigma.fst (fun y => (z y).1) (Builds.base enc n) i
  have w (c) (p : A.port c) :=
    h.wire c Sigma.fst (fun y => (z y).1) (fun _ => p) (Builds.base enc n) i
      (Known.const _ p)
  refine ⟨h.order.mul (hk.add (.const _ 1)),?_,?_,?_⟩
  · apply (test.map₂ t (fun u l => if u then a l else b l)).cong
    intro y
    change _ = if (z y).2.val < k y.1 then a ((G y.1).label (z y).1)
      else b ((G y.1).label (z y).1)
    split <;> simp_all only
  · intro c p
    apply (test.choose (cur.add (.const _ 1)) (d.mul (w c p).1)).cong
    intro y
    exact ((G y.1).next_number (k y.1) a b c p y.2).symm
  · intro c p
    apply (test.map₂ (w c p).2 (fun u q => if u then p else q)).cong
    intro y
    rw [Net.next_slot]
    dsimp only [z]
    split <;> simp_all only

end Holant.Cook.Directed
