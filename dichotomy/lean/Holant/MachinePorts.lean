import Holant.ManyExpansion
import Holant.MachineInput
import Holant.ListBook

/-! Addressing the original vertex records and ordered half-edges. -/
set_option autoImplicit false
namespace Holant.Oracle.Header
open Encoding
variable {D X : Type} {F : Alphabet D} {G : X → Instance F} {enc : X → Word}
  {v : ∀ x, Fin (G x).vertices} {j : ∀ x, Fin (F.degree ((G x).graph.label (v x)))}
  (h : Computes enc (fun x => input (G x))) (hv : Counts enc (fun x => (v x).val))
include h hv

theorem labelAt : Tests enc (fun x => (G x).graph.label (v x)) := by
  let l := fun x => List.ofFn (G x).graph.label
  let a := fun x => unary (G x).vertices
  let b := fun x => push (unary (G x).edges) (rows F (G x).graph)
  have k := skip (ls := l) (a := a) (b := b) h hv
  have z : Computes enc (fun x => push (front (a x) ((l x).drop (v x).val))
      (rest (a x) (b x) ((l x).drop (v x).val))) :=
    (k.drop (.const _ 1)).congr (fun x => peel _ _ _)
  have p : Computes enc (fun x => label ((G x).graph.label (v x))) := by
    refine z.fst.congr fun x => ?_
    have lt : (v x).val < (l x).length := by simp [l]
    rw [List.drop_eq_getElem_cons lt,front]
    simp [l]
  exact Known.finite fun i => (p.same (.const _ (label i))).iff fun _ => label_injective.eq_iff

theorem ports : Counts enc (fun x => F.degree ((G x).graph.label (v x))) :=
  (labelAt (v := v) h hv).number F.degree

theorem endAt (hj : Counts enc (fun x => (j x).val)) :
    Counts enc (fun x => (Many.ends (G x) ⟨v x,j x⟩).1.val) ∧
    Tests enc (fun x => (Many.ends (G x) ⟨v x,j x⟩).2) := by
  have l := Builds.atPosition (fun x i => vector fun t => slot ((G x).graph.pin ⟨i,t⟩))
    (body h).snd.snd v hv
  have m := Builds.atPosition (fun x t => slot ((G x).graph.pin ⟨v x,t⟩)) l j hj
  have q : Computes enc (fun x => (Many.ends (G x) ⟨v x,j x⟩).2 ::
      unary (Many.ends (G x) ⟨v x,j x⟩).1.val) := by
    refine m.congr fun x => ?_
    unfold Many.ends
    rw [Equiv.trans_apply]
    rcases (G x).graph.pin ⟨v x,j x⟩ with ⟨t,i⟩|p
    · rfl
    · exact p.elim
  exact ⟨q.drop (.const _ 1),(q.head.map (fun t => t.getD false))⟩

end Holant.Oracle.Header
