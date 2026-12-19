import Holant.MachineRegisterSolve

/-! Passing a list of closed pure chains through the finite
extension used by the Pauli solver. -/

set_option autoImplicit false
noncomputable section
namespace Holant.ClassicalSum.Cycle.Walk
variable {K L : Type} [Field K] [Field L] (θ : K →+* L)

def change (W : Walk K) : Walk L :=
  ⟨W.dim,W.steps,fun i => (W.matrices i).map θ⟩

theorem change_contraction (W : Walk K) :
    (change θ W).contraction = θ W.contraction := by
  simp only [contraction,change,Matrix.map_apply,map_sum,map_prod]
  rfl

theorem change_all (l : List (Walk K)) :
    ((l.map (change θ)).map contraction).prod = θ (product l) := by
  rw [product_correct]
  induction l with
  | nil => simp
  | cons w l ih => rw [List.map_cons,List.map_cons,List.prod_cons,
      List.map_cons,List.prod_cons,map_mul,change_contraction,ih]

end Holant.ClassicalSum.Cycle.Walk

namespace Holant.Oracle
open ClassicalSum.Cycle
variable {X : Type} {enc : X → Word} {K L : X → Type} [∀ x, Field (K x)]
  [∀ x, Field (L x)] [∀ x, Algebra (K x) (L x)] {e : Index K} {f : Index L}

theorem WalkProgram.extension {W : ∀ x, Walk (K x)}
    (h : WalkProgram enc e W) (g : Extension.Indexed enc e f) :
    WalkProgram enc f (fun x => Walk.change (algebraMap (K x) (L x)) (W x)) where
  dimension := h.dimension
  length := h.length
  entry t i a b ht hi ha hb := g.embed t _ ht (h.entry t i a b ht hi ha hb)

theorem Walks.extension {ws : ∀ x, List (Walk (K x))}
    (h : Walks enc e ws) (g : Extension.Indexed enc e f) :
    Walks enc f (fun x => (ws x).map (Walk.change (algebraMap (K x) (L x)))) where
  count := h.count.cong fun _ => by rw [List.length_map]
  get := by
    intro Y code t i ht hi
    let j : ∀ y, Fin (ws (t y)).length := fun y =>
      ⟨(i y).val,by simpa using (i y).isLt⟩
    let m := fun y => Walk.change (algebraMap (K (t y)) (L (t y))) ((ws (t y)).get (j y))
    have a : (fun y => ((ws (t y)).map (Walk.change (algebraMap (K (t y))
        (L (t y))))).get (i y)) = m := by
      funext y
      simp only [List.get_eq_getElem,List.getElem_map,m,j]
    rw [a]
    exact (h.get t j ht hi).extension (g.read t ht)

end Holant.Oracle
