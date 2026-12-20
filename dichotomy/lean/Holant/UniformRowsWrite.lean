import Holant.UniformRows
import Holant.UniformShapeMap

/-! Writing the dense rows from a fixed model. The arity relabelling
keeps each port in its original position, so the same rows supply the
machine whose graph alphabet records only degrees. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Modular.UniformResidue
open Integral Channel.Filtration Book Encoding
open scoped Classical

variable {D X : Type} [Fintype D]

private def dataRow (s : Data D) (v : s.W) : Word :=
  vector fun j => s.k.name (s.table v ((s.localTable v).order.symm j))

private theorem write_dataRow {enc : X → Word} {S : X → Data D}
    (d : Data.InputData enc S) (v : ∀ x, (S x).W)
    (hv : Read enc (fun x => (S x).nodes) v) :
    Computes enc (fun x => dataRow (S x) (v x)) := by
  have row : Read enc (fun x => functions ((S x).localTable (v x)) (fun _ => (S x).k))
      (fun x => (S x).table (v x)) := by
    apply Book.tabulate (d.labels_list hv)
    intro Y c r a hr ha
    exact d.entries r (fun y => v (r y)) a hr (hv.read r hr) ha
  exact row.build.congr fun x =>
    function_code ((S x).localTable (v x)) (fun _ => (S x).k) ((S x).table (v x))

variable [DecidableEq D] [Nonempty D] {F : Alphabet D} {K : X → Type}
    [∀ x, Field (K x)] {k : ℕ}
    (T : Model F) (G : X → Instance F) (b : ∀ j : F.Label, F.degree j ≤ k)
    (ρ : ∀ x, AdjoinRoot T.poly →+* K x) (e : Index K) {enc : X → Word}

set_option maxHeartbeats 600000 in
theorem rowWriteOriginal (h : Computes enc (fun x => Encoding.input (G x))) (ops : e.Algebra enc)
    (hρ : ∀ a : AdjoinRoot T.poly, e.Val enc (fun x => ρ x a)) :
    Computes enc (rowWord G e (fun x => entries T (ρ x) (G x))) := by
  let _ : ∀ x, Fintype (K x) := fun x => Fintype.ofEquiv _ (e.slot x).symm
  let i := Classical.choice ‹Nonempty D›
  let S := fun x => start T (ρ x) (e.slot x) i (G x)
  have d : Data.InputData enc S := given T (G := G) (ρ := ρ) (e := e) i h ops hρ
  let n := fun x => (G x).vertices
  have p : Computes (atIndex enc n) (fun y => enc y.1) := Builds.base _ _
  exact Builds.collect_vector (fun x => dataRow (S x)) (Header.vertices h)
    (write_dataRow (d.again Sigma.fst p) (fun y => y.2) (Unary.index enc n))

/-- Compute the rows used by the bounded-degree machine on the original graph bytes. -/
theorem rowWrite (h : Computes enc (fun x => Encoding.input (G x))) (ops : e.Algebra enc)
    (hρ : ∀ a : AdjoinRoot T.poly, e.Val enc (fun x => ρ x a)) :
    Computes enc (rowWord (fun x => reshape (G x) (fun v => b ((G x).graph.label v))) e
      (fun x => inputsEquiv (G x) (fun v => b ((G x).graph.label v)) (K x)
        (entries T (ρ x) (G x)))) :=
  rowWriteOriginal T G ρ e h ops hρ

end Holant.Oracle.Modular.UniformResidue
