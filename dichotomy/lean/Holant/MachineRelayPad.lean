import Holant.MachineWeylVarying
import Holant.MachineRelayCopy

/-!
# Packing a matrix label in the common physical width
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Holant.Oracle.Propagation
open Chart
open scoped Kronecker Classical

variable {X k D : Type} [Fintype D] [Field k] {d m : ℕ}

def cell (h : Fintype.card D ≤ d) (i : D) : Fin d :=
  ⟨(Fintype.equivFin D i).val,lt_of_lt_of_le (Fintype.equivFin D i).isLt h⟩

def pairPos (h : Fintype.card D ≤ d) (i : D × D) := (cell h i.1,cell h i.2)

def embed (_h : Fintype.card D ≤ d) (M : Matrix (D × D) (D × D) k) :=
  Matrix.of fun i j : Fin d × Fin d =>
    if p : i.1.val < Fintype.card D ∧ i.2.val < Fintype.card D ∧
        j.1.val < Fintype.card D ∧ j.2.val < Fintype.card D then
      M ((Fintype.equivFin D).symm ⟨_,p.1⟩,(Fintype.equivFin D).symm ⟨_,p.2.1⟩)
        ((Fintype.equivFin D).symm ⟨_,p.2.2.1⟩,(Fintype.equivFin D).symm ⟨_,p.2.2.2⟩)
    else 0

theorem embed_cell (h : Fintype.card D ≤ d) (M : Matrix (D × D) (D × D) k)
    (i j : D × D) : embed h M (pairPos h i) (pairPos h j) = M i j := by
  simp [embed,pairPos,cell]

def pack (h : Fintype.card D ≤ d) :
    Matrix (D × D) (D × D) k ↪ Matrix (Fin d × Fin d) (Fin d × Fin d) k :=
  ⟨embed h,fun a b e => Matrix.ext fun i j =>
    (embed_cell h a i j).symm.trans ((congrFun (congrFun e _) _).trans (embed_cell h b i j))⟩

theorem pack_apply (h : Fintype.card D ≤ d) (M : Matrix (D × D) (D × D) k) :
    pack h M = embed h M := rfl

def extendPair (g : m ≤ d) (p : Fin m × Fin m) := (Fin.castLE g p.1,Fin.castLE g p.2)

theorem extend_pair (g : m ≤ d) (h : Fintype.card D = m) (p : Fin m × Fin m) :
    let a := ((Fintype.equivFin D).trans (finCongr h)).symm
    extendPair g p = pairPos (h.le.trans g) (a.prodCongr a p) := by
  apply Prod.ext <;> apply Fin.ext <;> simp [extendPair,pairPos,cell]

variable {enc : X → Word} {K A I : X → Type} [∀ x, Field (K x)] [∀ x, Fintype (A x)]
  [∀ x, Fintype (I x)] {e : Index K} {Q : ∀ x, I x → Matrix (A x × A x) (A x × A x) (K x)}

theorem copies (h : ∀ x, Fintype.card (A x) ≤ d)
    (q : MatRead enc e (fun x => Cut.copy (pack (h x) ∘ Q x))) :
    Weyl.Table.Copies enc e Q := by
  intro Y code t ht m hm i j
  by_cases g : m ≤ d
  · let e' := extendPair g
    apply ((q (e' i.1,e' i.2) (e' j.1,e' j.2)).read t ht).cong
    intro y
    change (Cut.copy (pack (h (t y)) ∘ Q (t y))) (extendPair g i.1,extendPair g i.2)
      (extendPair g j.1,extendPair g j.2) = _
    rw [extend_pair g (hm y),extend_pair g (hm y),extend_pair g (hm y),extend_pair g (hm y)]
    simp only [Cut.copy,Matrix.sum_apply,Matrix.kroneckerMap_apply,Function.comp_apply,
      pack_apply,embed_cell,Weyl.reframe,Matrix.submatrix_apply]
    rfl
  exact (Builds.const _ []).congr (fun y => (g ((hm y).symm.le.trans (h (t y)))).elim)

end Holant.Oracle.Propagation
