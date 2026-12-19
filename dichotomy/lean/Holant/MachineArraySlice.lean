import Holant.MachineArrayTest

/-! Slicing lists and finding positions in an enumeration. -/

set_option autoImplicit false
namespace Holant.Oracle.Tape
open Encoding

variable {X : Type} {enc : X → Word} {n : X → ℕ}
variable {A : X → Type} {a : ∀ x, A x → Word} {l : ∀ x, List (A x)} {v : ∀ x, A x}
variable (h : Tape enc (fun x => array (a x)) l)
include h

theorem take (hn : Counts enc n) :
    Tape enc (fun x => array (a x)) (fun x => (l x).take (n x)) := by
  let k := fun x => ((l x).take (n x)).length
  have hk : Counts enc k :=
    ((hn.le h.count).choose hn h.count).cong (fun x => by rw [show k x = _ from List.length_take,
      min_def])
  apply of_get hk
  have t := h.read Sigma.fst (Builds.base enc k)
  have lt (y : Range k) : y.2.val < (l y.1).length :=
    y.2.isLt.trans_le (by rw [show k y.1 = _ from List.length_take]; exact min_le_right _ _)
  apply (t.getElem (Unary.index _ _) lt).cong
  intro y
  simp

theorem drop (hn : Counts enc n) :
    Tape enc (fun x => array (a x)) (fun x => (l x).drop (n x)) := by
  let k := fun x => ((l x).drop (n x)).length
  have hk : Counts enc k := (h.count.sub hn).cong (fun _ => List.length_drop.symm)
  apply of_get hk
  have t := h.read Sigma.fst (Builds.base enc k)
  have lt (y : Range k) : n y.1 + y.2.val < (l y.1).length := by
    have b := y.2.isLt
    simp only [k,List.length_drop] at b
    omega
  apply (t.getElem ((hn.atBase k).add (Unary.index _ _)) lt).cong
  intro y
  simp

theorem reverse : Tape enc (fun x => array (a x)) (fun x => (l x).reverse) := by
  let k := fun x => (l x).reverse.length
  have hk : Counts enc k := h.count.cong (fun _ => List.length_reverse.symm)
  apply of_get hk
  have t := h.read Sigma.fst (Builds.base enc k)
  have lt (y : Range k) : (l y.1).length - 1 - y.2.val < (l y.1).length := by
    have b := y.2.isLt
    simp only [k,List.length_reverse] at b
    omega
  have j := ((h.count.atBase k).sub (.const _ 1)).sub (Unary.index _ _)
  apply (t.getElem j lt).cong
  intro y
  simp [List.getElem_reverse]

theorem position {m : X → ℕ} {f : ∀ x, A x ≃ Fin (m x)}
    (hf : ∀ x, l x = List.ofFn (f x).symm)
    (hv : Tape enc a v) (inj : ∀ x, Function.Injective (a x)) :
    Counts enc (fun x => (f x (v x)).val) := by
  have sz : Counts enc m := h.count.cong (fun x => by rw [hf,List.length_ofFn])
  let e := Index.ordinal m
  apply e.determine sz
  have ht := h.read Sigma.fst e.origin
  have hv' := hv.read Sigma.fst e.origin
  have lt (y : (x : X) × Fin (m x)) : y.2.val < (l y.1).length := by
    rw [hf,List.length_ofFn]
    exact y.2.isLt
  apply ((ht.getElem e.element lt).eq hv' (fun y => inj y.1)).iff
  intro y
  simp only [hf,List.getElem_ofFn]
  exact (f y.1).symm_apply_eq

end Holant.Oracle.Tape
