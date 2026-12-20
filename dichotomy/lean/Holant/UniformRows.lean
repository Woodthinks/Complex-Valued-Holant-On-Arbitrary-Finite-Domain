import Holant.MachineClosed
import Holant.Size

/-!
# Uniform access to the local tables of a residue network

The graph supplies the degree and hence the column order of each row.
Only the field slots are stored, in vertex order. The tables can be
chosen independently of the model used to describe the network.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Modular.UniformResidue
open Integral Channel.Filtration Book Encoding
open scoped Classical

variable {D X : Type} [Fintype D] {F : Alphabet D} {K : X → Type}

private def rowBook (F : Alphabet D) (j : F.Label) : Book (Fin (F.degree j) → D) :=
  functions (fin (F.degree j)) (fun _ => Book.fixed D)

/-- A uniform bound for the number of columns, depending only on the alphabet. -/
def rowWidth (F : Alphabet D) : ℕ := ∑ j : F.Label, (rowBook F j).entries.length

section EncodingRows
variable (G : X → Instance F) (e : Index K)
    (t : ∀ x, Physical.Input (K x) D (ports (G x)))

private def rowAt (x : X) (v : Fin (G x).vertices) : Word :=
  vector fun z => unary (e.slot x (t x v ((rowBook F ((G x).graph.label v)).order.symm z))).val

/-- The vector of local tables, without a copy of the graph or field operations. -/
def rowWord (x : X) : Word := vector (rowAt G e t x)

private theorem vector_bound {m : ℕ} (f : Fin m → Word) (n : ℕ)
    (h : ∀ v, (f v).length ≤ n) :
    (vector f).length ≤ m * (2 * n + 1) := by
  rw [vector_length]
  calc
    _ ≤ ∑ _v : Fin m, (2 * n + 1) :=
      Finset.sum_le_sum fun v _ => Nat.add_le_add_right (Nat.mul_le_mul_left 2 (h _)) _
    _ = _ := by simp

theorem rowWord_length (x : X) :
    (rowWord G e t x).length ≤
      (G x).vertices * (2 * (rowWidth F * (2 * e.length x + 1)) + 1) := by
  apply vector_bound
  intro v
  have hw : (rowBook F ((G x).graph.label v)).entries.length ≤ rowWidth F :=
    Finset.single_le_sum (f := fun j => (rowBook F j).entries.length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  refine le_trans ?_ (Nat.mul_le_mul_right _ hw)
  apply vector_bound
  intro z
  rw [unary,List.length_replicate]
  exact (e.slot x _).isLt.le

theorem rowWord_cost :
    PolyCost (fun x => (G x).vertices + e.length x) (fun x => (rowWord G e t x).length) := by
  let n := fun x => (G x).vertices + e.length x
  have v : PolyCost n (fun x => (G x).vertices) :=
    (PolyCost.identity n).smaller fun x => Nat.le_add_right _ _
  have q : PolyCost n e.length :=
    (PolyCost.identity n).smaller fun x => Nat.le_add_left _ _
  have cell := ((PolyCost.const n 2).mul q).add (PolyCost.const n 1)
  have row := (PolyCost.const n (rowWidth F)).mul cell
  exact (v.mul (((PolyCost.const n 2).mul row).add (PolyCost.const n 1))).smaller
    (rowWord_length G e t)

end EncodingRows

variable [DecidableEq D] [Nonempty D] [∀ x, Field (K x)] [∀ x, Fintype (K x)]
    (T : Model F) (G : X → Instance F) (ρ : ∀ x, AdjoinRoot T.poly →+* K x)
    (e : Index K) (i : D) (t : ∀ x, Physical.Input (K x) D (ports (G x)))

set_option maxHeartbeats 600000 in
/-- Read the graph and the separately supplied rows into the initial flag state. -/
theorem rowAccess {enc : X → Word}
    (hg : Computes enc (fun x => Encoding.input (G x))) (ops : e.Algebra enc)
    (ht : Computes enc (rowWord G e t)) :
    Data.InputData enc (fun x =>
      (start T (ρ x) (e.slot x) i (G x)).loadState (fun _ _ => i,t x)) := by
  refine ⟨ops,list_fin (Header.edges hg),list_fin (Header.vertices hg),?_,?_,?_,?_,?_⟩
  · refine ⟨∑ j, F.degree j,fun x v => ?_⟩
    change Fintype.card (Fin (F.degree ((G x).graph.label v))) ≤ _
    rw [Fintype.card_fin]
    exact Finset.single_le_sum (f := F.degree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  · intro Y c r v hr hv
    exact list_fin (Header.ports (G := fun y => G (r y)) (v := v) (hg.read r hr) hv)
  · intro Y c r v j hr hv hj
    exact Header.endAt (G := fun y => G (r y)) (v := v) (j := j) (hg.read r hr) hv hj
  · exact fun _ _ _ _ => Known.const _ (fun _ => i)
  intro Y c r v a hr hv ha
  have l := Header.labelAt (G := fun y => G (r y)) (v := v) (hg.read r hr) hv
  have key := local_word (F := F) (t := a) l ha
  have pos := key.number (fun p => ((rowBook F p.1).order p.2).val)
  let b := fun y => rowBook F ((G (r y)).graph.label (v y))
  let cell := fun y z => unary (e.slot (r y) (t (r y) (v y) z)).val
  have row := Builds.atPosition (fun y => rowAt G e t (r y)) (ht.read r hr) v hv
  exact (Builds.atPosition (fun y z => cell y ((b y).order.symm z)) row
    (fun y => (b y).order (a y)) pos).congr fun y =>
      congrArg (cell y) ((b y).order.symm_apply_apply (a y))

end Holant.Oracle.Modular.UniformResidue
