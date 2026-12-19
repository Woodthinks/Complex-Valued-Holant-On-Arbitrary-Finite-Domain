import Holant.ListedCatalog
import Holant.ListSubset

/-! Three local predicates suffice for constructing every matrix entry. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Atlas
open Oracle Oracle.Book
open scoped Classical

variable {X Y : Type} {enc : X → Word} {code : Y → Word} {A : X → Atlas} {v : ∀ x, (A x).W}

structure Probe (enc : X → Word) (A : X → Atlas) extends Catalog enc A where
  present : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (t : ∀ y, Program.Label (A (r y)).G),
    Computes code (fun y => enc (r y)) → Read code (fun y => (A (r y)).scalarRows) t →
    Tests code (fun y => Program.present (A (r y)).G (t y))
  enabled : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y, (A (r y)).W)
    (b : ∀ y, ((A (r y)).G (v y)).Chart) (t : ∀ y, ((A (r y)).G (v y)).Label)
    (z : ∀ y, ((A (r y)).G (v y)).Cell (t y)),
    Computes code (fun y => enc (r y)) → Read code (fun y => (A (r y)).nodes) v →
    Read code (fun y => (A (r y)).charts (v y)) b →
    Read code (fun y => (A (r y)).labels (v y)) t →
    Read code (fun y => (A (r y)).cell (v y) (t y)) z →
    Tests code (fun y => ((A (r y)).G (v y)).Enabled (b y) (t y) (z y))
  pivot : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y, (A (r y)).W)
    (b : ∀ y, ((A (r y)).G (v y)).Chart) (j : ∀ y, ((A (r y)).G (v y)).Occ)
    (t : ∀ y, Testers (A (r y)).K ((A (r y)).V (((A (r y)).G (v y)).edge (j y))))
    (i : ∀ y, ((A (r y)).G (v y)).Idx (j y)),
    Computes code (fun y => enc (r y)) → Read code (fun y => (A (r y)).nodes) v →
    Read code (fun y => (A (r y)).charts (v y)) b →
    Read code (fun y => (A (r y)).occ (v y)) j →
    Read code (fun y => (A (r y)).tests (((A (r y)).G (v y)).edge (j y))) t →
    Read code (fun y => (A (r y)).idx (v y) (j y)) i →
    Tests code (fun y => i y ∈ pivotsOf (b y (j y)) (test (A (r y)).K (t y)))

theorem Probe.read (h : Probe enc A) (r : Y → X) (hr : Computes code (fun y => enc (r y))) :
    Probe code (A ∘ r) :=
  ⟨h.toCatalog.read r hr,
    fun s t hs => h.present (r ∘ s) t (hr.read s hs),
    fun s v b t z hs => h.enabled (r ∘ s) v b t z (hr.read s hs),
    fun s v b j t i hs => h.pivot (r ∘ s) v b j t i (hr.read s hs)⟩

theorem atom {U : X → Type} [∀ x, DecidableEq (U x)] {a : ∀ x, Book (U x)}
    {i j : ∀ x, U x} (hi : Read enc a i) (hj : Read enc a j) :
    Poly.Ints enc (fun x => Poly.atom (i x) (j x)) :=
  (Book.eq hj hi).signed (.const _ 1) (.const _ 0)

theorem polar {U : X → Type} {u : ∀ x, Poly.Row (U x)} {i : ∀ x, U x} {b : X → Bool}
    (hb : Tests enc b) (h : Poly.Ints enc (fun x => u x (i x))) :
    Poly.Ints enc (fun x => Poly.polar (b x) (u x) (i x)) := by
  apply ((hb.map (· = true)).signed h.neg h).cong
  intro x
  cases b x <;> rfl

theorem sum_at {U V : X → Type} [∀ x, Fintype (V x)]
    {u : ∀ x, V x → Poly.Row (U x)} {i : ∀ x, U x} {b : ∀ x, Book (V x)}
    (h : Listable enc b)
    (k : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (j : ∀ y, V (r y)),
      Computes code (fun y => enc (r y)) → Read code (fun y => b (r y)) j →
      Poly.Ints code (fun y => u (r y) (j y) (i (r y)))) :
    Poly.Ints enc (fun x => (∑ t, u x t) (i x)) :=
  (Book.sum h (f := fun x t => u x t (i x)) k).cong fun _ => (Finset.sum_apply _ _ _).symm

theorem Probe.scalar (h : Probe enc A) :
    Poly.Given enc (fun x => (A x).blocks) (fun x => (A x).scalarRows)
      (fun x => Program.scalar (A x).G) := by
  refine ⟨h.blocks,h.toCatalog.scalar,?_⟩
  intro Y c r t i hr ht hi
  have w := h.node r _ hr (Book.first ht)
  simp only [Program.scalar,ite_apply,Pi.zero_apply]
  refine (h.present r t hr ht).signed (Signed.neg ?_) (.const _ 0)
  apply sum_at w.pos
  intro Z d s j hs hj
  apply polar (w.sign s j hs hj)
  have g := w.pick s _ j hs ((Book.second ht).read s hs) hj
  exact atom (w.edge s _ hs g) (hi.read s hs)

end Holant.Channel.Filtration.Atlas
