import Holant.MachineScanPage
import Holant.MachineArrayTest
import Holant.MachineMatRead
import Holant.MachineRetain
import Holant.MachineElement

/-! Encoded pages of the numerical scan. A machine can read the copy
tensor, slot count, and addressed exchange matrix and execute the three
physical page operations over the computational field. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Transfer.Page
open Matrix Encoding
open scoped Classical

variable {X Y : Type} {K : X → Type} [∀ x, Field (K x)]
  [Fintype Y] {enc : X → Word} {e : Index K} {d : ℕ}

abbrev PairIndex (Y : Type) := (Y × Y) × (Y × Y)
abbrev Copy (Y K : Type) := Matrix (Y × Y) (Y × Y) K

private def fieldName (e : Index K) (x : X) (a : K x) : Word := unary (e.slot x a).val

private def matrixName (e : Index K) (x : X) (M : Copy Y (K x)) : Word :=
  (Index.fixed X (PairIndex Y)).table x (fun j => fieldName e x (M j.1 j.2))

/-- The page is indexed by the physical end. Its only variable-length
field inside a local page is the unary encoding of scalar entries. -/
def name (e : Index K) (x : X) (q : Page d Y (K x)) : Word :=
  push (unary q.count) (push (matrixName e x q.copy) (Tape.array (matrixName e x) (List.ofFn q.cell)))

def space (E : Type) [Fintype E] (d k : ℕ) : ℕ :=
  let m := Fintype.card (PairIndex E) * (2*k+1)
  4*d + 2 + (d+1)*(2*m+1)

omit [∀ x, Field (K x)] in
theorem name_bound (e : Index K) (x : X) (q : Page d Y (K x)) (h : q.count ≤ d) :
    (name e x q).length ≤ space Y d (e.length x) := by
  let m := Fintype.card (PairIndex Y) * (2*e.length x+1)
  have matrixBound (M : Copy Y (K x)) : (matrixName e x M).length ≤ m := by
    apply Oracle.vector_size
    intro i
    let j := ((Index.fixed X (PairIndex Y)).slot x).symm i
    simpa only [fieldName,Encoding.unary,List.length_replicate] using
      ((e.slot x (M j.1 j.2)).isLt).le
  have cells := Tape.array_bound (matrixName e x) (List.ofFn q.cell) (m := m) (n := d)
    (by simp) (fun T _ => matrixBound T)
  have copy := matrixBound q.copy
  simp only [name,Encoding.push_length,Encoding.unary,List.length_replicate]
  unfold space
  change 2*q.count+1 + (2*(matrixName e x q.copy).length+1 + _) ≤ 4*d+2+(d+1)*(2*m+1)
  rw [Nat.add_mul]
  omega

omit [∀ x, Field (K x)] in
private theorem matrix_encode {M : ∀ x, Copy Y (K x)} (h : MatRead enc e M) :
    Tape enc (matrixName e) M := by
  let f (l : List (PairIndex Y)) (x : X) := pack (l.map fun i => fieldName e x (M x i.1 i.2))
  have seq (l : List (PairIndex Y)) : Computes enc (f l) := by
    induction l with
    | nil => exact .const _ []
    | cons i l ih => exact (h i.1 i.2).ordinal.field ih
  let l := List.ofFn (Fintype.equivFin (PairIndex Y)).symm
  have t : Tape enc (fun _ => id) (f l) := seq l
  exact t.cast (fun x => by
    simp only [id_eq,f,l,List.map_ofFn,matrixName,Index.fixed,Index.table,vector,Function.comp_def]
    rfl)

omit [∀ x, Field (K x)] in
private theorem matrix_decode {M : ∀ x, Copy Y (K x)} (h : Tape enc (matrixName e) M) :
    MatRead enc e M := fun i j =>
  (Index.fixed X (PairIndex Y)).lookup h (.const _ ((Fintype.equivFin (PairIndex Y) (i,j)).val))

variable {q : ∀ x, Page d Y (K x)}

omit [∀ x, Field (K x)] in
theorem read_count (h : Tape enc (name e) q) : Counts enc (fun x => (q x).count) := h.build.fst

omit [∀ x, Field (K x)] in
theorem read_copy (h : Tape enc (name e) q) : MatRead enc e (fun x => (q x).copy) :=
  matrix_decode h.build.snd.fst

omit [∀ x, Field (K x)] in
theorem read_cell (h : Tape enc (name e) q) {k : X → Fin d}
    (hk : Counts enc (fun x => (k x).val)) : MatRead enc e (fun x => (q x).cell (k x)) := by
  have hcell : Tape enc (fun x => Tape.array (matrixName e x)) (fun x => List.ofFn (q x).cell) :=
    h.build.snd.snd
  exact matrix_decode ((hcell.getElem hk (fun x => by simp)).cong (fun x => by simp))

omit [∀ x, Field (K x)] in
theorem encode (count : Counts enc (fun x => (q x).count))
    (copy : MatRead enc e (fun x => (q x).copy))
    (entry : ∀ j, MatRead enc e (fun x => (q x).cell j)) : Tape enc (name e) q := by
  have out (l : List (Fin d)) : Tape enc (fun x => Tape.array (matrixName e x))
      (fun x => l.map (q x).cell) := by
    induction l with
    | nil => exact Tape.nil _ _
    | cons j l hl => exact (matrix_encode (entry j)).cons hl
  have slots := (out (List.ofFn (fun j : Fin d => j))).cong (w := fun x => List.ofFn (q x).cell)
    (fun x => by simp [List.map_ofFn,Function.comp_def])
  exact count.field ((matrix_encode copy).build.field slots.build)

omit [∀ x, Field (K x)] in
theorem write_whole {M : ∀ x, Copy Y (K x)} (h : MatRead enc e M) :
    Tape enc (name e) (fun x => whole (d := d) (M x)) :=
  encode (.const _ 1) h (fun _ i j => h (Equiv.prodComm Y Y i) j)

omit [∀ x, Field (K x)] in
theorem write_dual (h : Tape enc (name e) q) : Tape enc (name e) (fun x => (q x).dual) :=
  encode (q := fun x => (q x).dual) (read_count (q := q) h) (read_copy (q := q) h).tr
    (fun j => (read_cell (q := q) h (k := fun _ => j) (.const _ j.val)).tr)

theorem write_split (h : Tape enc (name e) q) (ops : e.RingOps false (fun _ => True) enc)
    {k : X → Fin d} (hk : Counts enc (fun x => (k x).val))
    {M : ∀ x, Copy Y (K x)} (m : MatRead enc e M) :
    Tape enc (name e) (fun x => (q x).split (k x) (M x)) := by
  apply encode (q := fun x => (q x).split (k x) (M x)) ((read_count (q := q) h).add (.const _ 1))
    (read_copy (q := q) h)
  intro j i t
  have number : Counts enc (fun _ => j.val) := .const _ _
  have a := number.eq hk
  have b := number.eq (read_count h)
  have child := MatRead.mul ops m (read_cell h hk)
  have old := read_cell h (k := fun _ => j) (.const _ j.val)
  refine (Index.Item.choose (a.iff (fun _ => Fin.ext_iff.symm)) (m i t)
    (Index.Item.choose b (child i t) (old i t))).cong (fun x => ?_)
  by_cases h₁ : j = k x <;> by_cases h₂ : j.val = (q x).count <;> simp [split,h₁,h₂]

end Holant.Oracle.Chart.Transfer.Page
