import Holant.MachineScanPrimal

/-! Executable extraction of a single retained exchange. The large
auxiliary matrices have constant dimensions for fixed local arity. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Oracle.Chart.Purify
open Matrix
open scoped Kronecker

variable {X Y R J : Type} [Fintype X] [DecidableEq X]
  {K : J → Type} [∀ j, Field (K j)] {k : Index K} {enc : J → Word}
  {Q A B : ∀ j, Matrix (Pair X) (Pair X) (K j)}
  {f : ∀ j, X → K j}
  (ops : k.RingOps false (fun _ => True) enc)

include ops

theorem program (e : X ≃ Y × R)
    (hq : MatRead enc k Q) (ha : MatRead enc k A) (hb : MatRead enc k B)
    (hf : ∀ i, k.Item false (fun _ => True) enc (fun j => f j i)) :
    MatRead enc k (fun j => array e (Q j) (A j) (B j) (f j)) := by
  have one := MatRead.one ops X
  have two := MatRead.one ops (Pair X)
  have q : MatRead enc k (fun j => quad (Q j)) := by
    have a := MatRead.pair ops hq two
    exact MatRead.mul ops (MatRead.pair ops hq hq)
      (N := fun j => (Q j ⊗ₖ (1 : Matrix (Pair X) (Pair X) (K j))).submatrix (weave X) (weave X))
      (fun i s => a (weave X i) (weave X s))
  have v : MatRead enc k (fun j => ket (f j)) := fun i _ => hf i
  have u := MatRead.mul ops q (MatRead.pair ops two (MatRead.pair ops v one))
  have t : MatRead enc k (fun j => stage (Q j) (B j) (f j)) :=
    MatRead.mul ops (MatRead.pair ops two hb) u
  have a : MatRead enc k (fun j => (stage (Q j) (B j) (f j)).submatrix (order X) id) :=
    fun i s => t (order X i) s
  have z := MatRead.mul ops (MatRead.pair ops one (MatRead.pair ops ha one)) a
  exact fun i s => z (place e (i,s.1)) s.2

variable [Fintype Y] [DecidableEq Y] [Fintype R]
  {P : ∀ j, Matrix Y Y (K j)} {d : ℕ}
  {L : J → Type} [∀ j, Field (L j)] [∀ j, Algebra (K j) (L j)]
  {W : ∀ j, Matrix (Pair Y) (Pair Y) (L j)}

theorem extraction (e : X ≃ Y × R)
    (hq : MatRead enc k Q) (ha : MatRead enc k A) (hb : MatRead enc k B)
    (hf : ∀ i, k.Item false (fun _ => True) enc (fun j => f j i))
    (hp : MatRead enc k P)
    (h : ∀ j, let ι := algebraMap (K j) (L j)
      Observed d (array e ((Q j).map ι) ((A j).map ι) ((B j).map ι) (ι ∘ f j))
        ((P j).map ι) (W j)) :
    ∃ V, MatRead enc k V ∧ MatRead enc k (fun j => V j * V j) ∧
      ∀ j, (V j).map (algebraMap (K j) (L j)) = W j := by
  have key (j : J) : ∃ V, Observed d (array e (Q j) (A j) (B j) (f j)) (P j) V ∧
      V.map (algebraMap (K j) (L j)) = W j := by
    apply Observed.descend
    rw [array_map]
    exact h j
  choose V v g using key
  have r := Observed.read ops (program ops e hq ha hb hf) hp v
  exact ⟨V,r,MatRead.mul ops r r,g⟩

end Holant.Oracle.Chart.Purify
