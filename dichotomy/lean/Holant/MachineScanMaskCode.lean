import Holant.MachineScanGridView

/-! Read a fixed padded mask directly from numerical pages and form the
matrices consumed by the local projection and cut algorithms. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Transfer.Page
open Matrix
open scoped Classical

variable {X E I : Type} [Fintype E] [Fintype I] {K : X → Type} [∀ x, Field (K x)]
  {enc : X → Word} {e : Index K} {d : ℕ} {q : ∀ x, Page d E (K x)}

omit [∀ x, Field (K x)] [Fintype I] in
theorem read_slot (h : Tape enc (name e) q) {k : X → Fin d} (hk : Counts enc (fun x => (k x).val)) :
    MatRead enc e (fun x => (q x).slot (k x)) := by
  intro i j
  refine (Index.Item.choose (hk.lt (read_count h)) (read_cell h hk i j) (read_copy h i j)).cong ?_
  intro x
  by_cases hk : (k x).val < (q x).count <;> simp [slot,hk]

omit [Fintype I] in
theorem read_mask (h : Tape enc (name e) q) (ops : e.RingOps false (fun _ => True) enc)
    (l : List (Fin d)) : MatRead enc e (fun x => (q x).mask l) := by
  have read (l : List (Fin d)) : MatRead enc e (fun x => (l.map (q x).slot).prod) := by
    induction l with
    | nil => exact MatRead.one ops _
    | cons k l ih => exact MatRead.mul ops (read_slot h (k := fun _ => k) (.const _ k.val)) ih
  exact MatRead.mul ops (read l) (read_copy h)

omit [Fintype E] in
theorem read_vertexGate (ops : e.RingOps false (fun _ => True) enc)
    {M : ∀ x, I → Copy E (K x)} (h : ∀ i, MatRead enc e (fun x => M x i)) :
    MatRead enc e (fun x => BasisMap.vertexGate (M x)) := by
  intro i j
  exact ops.prod_fixed (fun t => h t (i.1 t,i.2 t) (j.1 t,j.2 t))

theorem read_vertexMask (ops : e.RingOps false (fun _ => True) enc)
    {q : ∀ x, I → Page d E (K x)} (h : ∀ i, Tape enc (name e) (fun x => q x i))
    (l : I → List (Fin d)) : MatRead enc e (fun x => BasisMap.vertexGate (fun i => (q x i).mask (l i))) :=
  read_vertexGate ops (fun i => read_mask (h i) ops (l i))

end Holant.Oracle.Chart.Transfer.Page
