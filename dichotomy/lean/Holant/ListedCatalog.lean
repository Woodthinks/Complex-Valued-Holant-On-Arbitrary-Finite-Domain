import Holant.ListedAtlas

/-! Local table access and the induced enumeration of the flag program. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Atlas
open Oracle Oracle.Book
open scoped Classical

variable {X : Type} {enc : X → Word} {A : X → Atlas} {v : ∀ x, (A x).W}

structure Node (enc : X → Word) (A : X → Atlas) (v : ∀ x, (A x).W) : Prop where
  occ : Listable enc (fun x => (A x).occ (v x))
  pos : Listable enc (fun x => (A x).pos (v x))
  labels : Listable enc (fun x => (A x).labels (v x))
  charts : Listable enc (fun x => (A x).charts (v x))
  cells : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (t : ∀ y, ((A (r y)).G (v (r y))).Label),
    Computes code (fun y => enc (r y)) → Read code (fun y => (A (r y)).labels (v (r y))) t →
    Listable code (fun y => (A (r y)).cell (v (r y)) (t y))
  indices : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (j : ∀ y, ((A (r y)).G (v (r y))).Occ),
    Computes code (fun y => enc (r y)) → Read code (fun y => (A (r y)).occ (v (r y))) j →
    Listable code (fun y => (A (r y)).idx (v (r y)) (j y))
  edge : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (j : ∀ y, ((A (r y)).G (v (r y))).Occ),
    Computes code (fun y => enc (r y)) → Read code (fun y => (A (r y)).occ (v (r y))) j →
    Read code (fun y => (A (r y)).blocks) (fun y => ((A (r y)).G (v (r y))).edge (j y))
  sign : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, ((A (r y)).G (v (r y))).Pos),
    Computes code (fun y => enc (r y)) → Read code (fun y => (A (r y)).pos (v (r y))) i →
    Tests code (fun y => ((A (r y)).G (v (r y))).dual (i y))
  pick : ∀ {Y : Type} {code : Y → Word} (r : Y → X)
    (t : ∀ y, ((A (r y)).G (v (r y))).Label) (i : ∀ y, ((A (r y)).G (v (r y))).Pos),
    Computes code (fun y => enc (r y)) → Read code (fun y => (A (r y)).labels (v (r y))) t →
    Read code (fun y => (A (r y)).pos (v (r y))) i →
    Read code (fun y => (A (r y)).occ (v (r y)))
      (fun y => ((A (r y)).G (v (r y))).pick (t y) (i y))

structure Catalog (enc : X → Word) (A : X → Atlas) : Prop where
  nodes : Listable enc (fun x => (A x).nodes)
  blocks : Listable enc (fun x => (A x).blocks)
  tests : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (e : ∀ y, (A (r y)).E),
    Computes code (fun y => enc (r y)) → Read code (fun y => (A (r y)).blocks) e →
    Listable code (fun y => (A (r y)).tests (e y))
  node : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (t : ∀ y, (A (r y)).W),
    Computes code (fun y => enc (r y)) → Read code (fun y => (A (r y)).nodes) t →
    Node code (A ∘ r) t

theorem Node.read (h : Node enc A v) {Y : Type} {code : Y → Word} (r : Y → X)
    (hr : Computes code (fun y => enc (r y))) : Node code (A ∘ r) (fun y => v (r y)) :=
  ⟨h.occ.read r hr,h.pos.read r hr,h.labels.read r hr,h.charts.read r hr,
    fun s t hs => h.cells (r ∘ s) t (hr.read s hs),
    fun s j hs => h.indices (r ∘ s) j (hr.read s hs),
    fun s j hs => h.edge (r ∘ s) j (hr.read s hs),
    fun s i hs => h.sign (r ∘ s) i (hr.read s hs),
    fun s t i hs => h.pick (r ∘ s) t i (hr.read s hs)⟩

theorem Catalog.read (h : Catalog enc A) {Y : Type} {code : Y → Word} (r : Y → X)
    (hr : Computes code (fun y => enc (r y))) : Catalog code (A ∘ r) :=
  ⟨h.nodes.read r hr,h.blocks.read r hr,fun s e hs => h.tests (r ∘ s) e (hr.read s hs),
    fun s t hs => h.node (r ∘ s) t (hr.read s hs)⟩

theorem Node.pairs (h : Node enc A v) : Listable enc (fun x => (A x).pairIdx (v x)) :=
  list_sigma h.occ fun r j hr hj =>
    list_prod (h.indices r j hr hj) (h.indices r j hr hj)

theorem Node.checks (h : Node enc A v) : Listable enc (fun x => (A x).localChecks (v x)) :=
  list_union (list_fixed Unit _) (list_union
    (list_sigma h.occ fun r j hr hj => list_prod (h.indices r j hr hj) (list_fixed Bool _))
    (list_union h.pairs (list_sigma h.labels h.cells)))

theorem Catalog.marks (h : Catalog enc A) : Listable enc (fun x => (A x).marks) :=
  list_sigma h.nodes fun r t hr ht => (h.node r t hr ht).charts

theorem Catalog.scalar (h : Catalog enc A) : Listable enc (fun x => (A x).scalarRows) :=
  list_sigma h.nodes fun r t hr ht => (h.node r t hr ht).labels

theorem Catalog.rows (h : Catalog enc A) : Listable enc (fun x => (A x).rows) := by
  refine list_sigma h.nodes ?_
  intro Y c r v hr hv
  have g := h.node r v hr hv
  exact list_union (list_fixed Bool _) (list_union
    (list_sigma g.occ fun s j hs hj => list_prod
      (h.tests (r ∘ s) _ (hr.read s hs) (g.edge s j hs hj)) (list_fixed Bool _))
    (list_prod g.charts (list_union (list_fixed Unit _) g.checks)))

theorem list_option {B : X → Type} {b : ∀ x, Book (B x)} (h : Listable enc b) :
    Listable enc (fun x => option (b x)) :=
  list_transport (list_union (list_fixed Unit _) h) _

theorem Catalog.cols (h : Catalog enc A) : Listable enc (fun x => (A x).cols) := by
  refine list_union (list_fixed Unit _) (list_union (list_sigma h.blocks h.tests)
    (list_sigma h.nodes ?_))
  intro Y c r v hr hv
  have g := h.node r v hr hv
  exact list_prod g.charts (list_option (list_sigma g.occ g.indices))

end Holant.Channel.Filtration.Atlas
