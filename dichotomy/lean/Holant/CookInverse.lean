import Holant.CookDirected
import Holant.MachineOrbitIndex

/-! Reading a wire permutation backwards by exhaustive bounded search. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed.Available
open Oracle
open scoped Classical

variable {C X L : Type} {A : Bundle C} {ε : Bool} {ok : Answer → Prop}
variable {enc : X → Word} {G : X → Net A L}

theorem inverse (h : Available ε ok enc G) (c : C) (p : A.port c) :
    Unary ε ok (atIndex enc (fun x => (G x).n))
      (fun y => (((G y.1).wire c).symm (y.2,p)).1.val) ∧
    Known ε ok (atIndex enc (fun x => (G x).n))
      (fun y => (((G y.1).wire c).symm (y.2,p)).2) := by
  let n := fun x => (G x).n
  let m := fun y : Range n => n y.1
  let a := fun y : Range n => ((G y.1).wire c).symm (y.2,p)
  let d := atIndex enc n
  let r := atIndex d m
  have u : Unary ε ok d m := h.order.atBase n
  have i := (Unary.index (ε := ε) (ok := ok) enc n).atBase m
  have j := Unary.index (ε := ε) (ok := ok) d m
  have hit (q : A.port c) : Known ε ok r (fun z => a z.1 = (z.2,q)) := by
    obtain ⟨f,g⟩ := h.wire c (fun z : Range m => z.1.1) (fun z => z.2) (fun _ => q)
      ((Builds.base enc n).atBase m) j (.const _ q)
    apply ((f.eq i).and (g.eq (.const _ p))).iff
    intro z
    unfold a
    rw [Equiv.symm_apply_eq,eq_comm (a := (z.1.2,p)),Prod.ext_iff]
    simp only [Fin.ext_iff]
  constructor
  · have good : Known ε ok r (fun z => (a z.1).1 = z.2) := by
      apply (Known.all (p := fun z q => a z.1 ≠ (z.2,q)) (fun q => (hit q).not)).not.iff
      intro z
      simp [Prod.ext_iff]
    apply (Unary.sum (fun y l => if (a y).1 = l then l.val else 0) u
      (good.choose j (.const _ 0))).cong
    intro y
    simp [a]
  · let : Nonempty (A.port c) := ⟨p⟩
    apply Known.finite
    intro q
    apply (Known.allFin (fun y l => a y ≠ (l,q)) u (hit q).not).not.iff
    intro y
    simp [a,Prod.ext_iff]

end Holant.Cook.Directed.Available
