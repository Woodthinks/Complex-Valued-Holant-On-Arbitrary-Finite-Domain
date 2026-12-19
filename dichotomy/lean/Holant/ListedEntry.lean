import Holant.ListedNode
import Holant.ListedPivot

/-! Reading supported words, and testing pivots in local coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
open Oracle Oracle.Book Physical
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
namespace Data
variable {X Y : Type} {enc : X → Word} {code : Y → Word} {S : X → Data D}
  {v : ∀ x, (S x).W} {i : ∀ x, (S x).I (v x)}
  {e : ∀ x, (S x).C × D}
variable {t : ∀ x, ((S x).P (v x)).Label}
  {z : ∀ x, ((S x).P (v x)).Cell (t x)}
  {b : ∀ x, ((S x).P (v x)).Chart}
  {j : ∀ x, ((S x).P (v x)).Occ}
  {u : ∀ x, ((S x).P (v x)).Idx (j x)}
  (h : InputData enc S) (hv : Read enc (fun x => (S x).nodes) v)
include h hv

theorem InputData.word (ht : Read enc (fun x => (S x).localTable (v x)) t)
    (hz : Read enc (fun x => (S x).atlas.cell (v x) (t x)) z) :
    Read enc (fun x => (S x).localTable (v x))
      (fun x => Physical.word (S x).K (S x).pin (S x).label (v x) (t x) (z x)) := by
  have g := h.node hv
  apply Book.tabulate g.pos
  intro Y c r i hr hi
  have k := g.pick r _ i hr (ht.read r hr) hi
  have w := g.edge r _ hr k
  have d := Book.lookup (g.pos.read r hr) (hz.read r hr) hi
  exact Book.fixed_read ((h.again r hr).coord w (j := fun y => z (r y) (i y)) d)

theorem InputData.entry (ht : Read enc (fun x => (S x).localTable (v x)) t)
    (hz : Read enc (fun x => (S x).atlas.cell (v x) (t x)) z) :
    (order S).Val enc (fun x => ((S x).P (v x)).entry (t x) (z x)) :=
  h.entries id _ _ (Builds.identity _) hv (h.word hv ht hz)

theorem InputData.pivot
    (hb : Read enc (fun x => (S x).vertexFrames (v x)) b)
    (hj : Read enc (fun x => (S x).occurrences (v x)) j)
    {w : ∀ x, Testers (S x).K (Family (S x).K (S x).label (((S x).P (v x)).edge (j x)))}
    (hw : Read enc (fun x => (S x).tester (((S x).P (v x)).edge (j x))) w)
    (hu : Read enc (fun x => (S x).atlas.idx (v x) (j x)) u) :
    Tests enc (fun x => u x ∈ pivotsOf (b x (j x)) (test (S x).K (w x))) := by
  have g := Book.lookup (h.node hv).occ hb hj
  have p := h.small (h.home hv hj)
  exact p.pivot (fun x => (S x).origin (((S x).P (v x)).edge (j x))) (i := u) g hw hu

theorem InputData.present (ht : Read enc (fun x => (S x).localTable (v x)) t) :
    Tests enc (fun x => Program.present (S x).P ⟨v x,t x⟩) := by
  have g := h.node hv
  apply Book.any (g.cells id _ (Builds.identity _) ht)
  intro Y c r z hr hz
  have p := h.again r hr
  exact ((p.entry (hv.read r hr) (ht.read r hr) hz).eq p.ops.zero).not

end Data
end Holant.Channel.Filtration
