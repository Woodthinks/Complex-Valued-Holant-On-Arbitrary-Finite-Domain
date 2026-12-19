import Holant.ListedMatrix

/-!
# Bit complexity of the rigidity test

The nonconstant and the scalar tests both reduce to positivity of
specific slack coordinates. The same LP point supplies the move when a
test succeeds.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Atlas
open Oracle Oracle.Book
open scoped Classical

variable {X Y : Type} {enc : X → Word} {code : Y → Word} {A : X → Atlas} {v : ∀ x, (A x).W}

variable {b : ∀ x, ((A x).G (v x)).Chart} {i : ∀ x, Program.Column (A x).G}
  {u : ∀ x, Program.Mark (A x).G}

def Gap (A : Atlas) (s : LP.Solver) (u : Program.Mark A.G)
    (t : Σ j : (A.G u.1).Occ, (A.G u.1).Idx j × (A.G u.1).Idx j) :=
  t.2.1 ≤ t.2.2 ∧ 0 < Poly.eval
    (A.markLP u ⟨u.1,(A.G u.1).marked u.2 t.1 t.2.1 t.2.2⟩) (A.marked s u)

theorem exists_gap (A : Atlas) (s : LP.Solver) (u : Program.Mark A.G) :
    (∃ t, A.Gap s u t) ↔ Program.Witness A.G u (A.marked s u) := by
  constructor
  · rintro ⟨⟨j,i,k⟩,hl,h⟩
    exact ⟨j,i,k,hl,(Program.gap_iff _ _ _ hl).mp h⟩
  rintro ⟨j,i,k,hl,h⟩
  exact ⟨⟨j,i,k⟩,hl,(Program.gap_iff _ _ _ hl).mpr h⟩

variable (s : LP.Solver)

theorem Probe.gap (h : Probe enc A) (hu : Read enc (fun x => (A x).marks) u)
    {t : ∀ x, Σ j : ((A x).G (u x).1).Occ, ((A x).G (u x).1).Idx j × ((A x).G (u x).1).Idx j}
    (ht : Read enc (fun x => (A x).pairIdx (u x).1) t) :
    Tests enc (fun x => (A x).Gap s (u x) (t x)) := by
  have q := Book.second ht
  have j := Book.first ht
  have i := Book.left q
  have k := Book.right q
  have l := name_gap (Book.first hu) (Book.second hu) j i k
  exact (idx_le i k).and ((h.matrix hu).strict_row s l)

theorem Probe.witness (h : Probe enc A) (hu : Read enc (fun x => (A x).marks) u) :
    Tests enc (fun x => Program.Witness (A x).G (u x) ((A x).marked s (u x))) := by
  have g := h.node id _ (.identity _) (Book.first hu)
  apply (Book.any g.pairs (f := fun x => (A x).Gap s (u x)) ?_).iff
  · exact fun _ => exists_gap _ _ _
  intro Y c r t hr ht
  exact (h.read r hr).gap s (hu.read r hr) ht

theorem Probe.strict (h : Probe enc A) {t : ∀ x, Program.Label (A x).G}
    (ht : Read enc (fun x => (A x).scalarRows) t) :
    Tests enc (fun x => 0 < Poly.eval (Program.scalar (A x).G (t x)) ((A x).scalar s)) :=
  h.scalar.strict_row s ht

include s in
theorem Probe.rigid (h : Probe enc A) : Tests enc (fun x => Program.Rigid (A x).G) := by
  have w := Book.all h.toCatalog.marks
    (f := fun x u => ¬ Program.Witness (A x).G u ((A x).marked s u))
    fun r _ hr hu => ((h.read r hr).witness s hu).not
  have t := Book.all h.toCatalog.scalar
    (f := fun x u => ¬ 0 < Poly.eval (Program.scalar (A x).G u) ((A x).scalar s))
    fun r _ hr ht => ((h.read r hr).strict s ht).not
  exact (w.and t).iff fun x => ((A x).criterion s).symm

end Holant.Channel.Filtration.Atlas
