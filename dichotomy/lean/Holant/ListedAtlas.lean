import Holant.ListFunction
import Holant.ListedSolution
import Holant.ChannelFlagRigid

/-!
# The finite data of the flag system

An atlas names the graph, the local coordinate systems, the test tuples
and the input tables. All LP names are derived from those six lists and
the local indices. The field and vector spaces can change with the input.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
open Oracle Oracle.Book
open scoped Classical

structure Atlas where
  K : Type
  [field : Field K]
  W : Type
  E : Type
  [vertices : Fintype W]
  [edges : Fintype E]
  V : E → Type
  [add : ∀ e, AddCommGroup (V e)]
  [action : ∀ e, Module K (V e)]
  [finite : ∀ e, Fintype (V e)]
  [dim : ∀ e, FiniteDimensional K (V e)]
  G : W → Patch K V
  nodes : Book W
  blocks : Book E
  tests : ∀ e, Book (Testers K (V e))
  occ : ∀ v, Book (G v).Occ
  pos : ∀ v, Book (G v).Pos
  labels : ∀ v, Book (G v).Label
  charts : ∀ v, Book (G v).Chart

attribute [instance] Atlas.field Atlas.vertices Atlas.edges Atlas.add Atlas.action Atlas.finite Atlas.dim

namespace Atlas
variable (A : Atlas)

def idx (v : A.W) (j : (A.G v).Occ) : Book ((A.G v).Idx j) := fin _
def cell (v : A.W) (t : (A.G v).Label) : Book ((A.G v).Cell t) :=
  functions (A.pos v) fun i => A.idx v ((A.G v).pick t i)
def marks : Book (Program.Mark A.G) := Book.sigma A.nodes A.charts
def scalarRows : Book (Program.Label A.G) := Book.sigma A.nodes A.labels
def pairIdx (v : A.W) : Book (Σ j : (A.G v).Occ, (A.G v).Idx j × (A.G v).Idx j) :=
  Book.sigma (A.occ v) fun j => prod (A.idx v j) (A.idx v j)
def localChecks (v : A.W) : Book (A.G v).Check :=
  union (Book.fixed Unit) (union
    (Book.sigma (A.occ v) fun j => prod (A.idx v j) (Book.fixed Bool))
    (union (A.pairIdx v) (Book.sigma (A.labels v) (A.cell v))))
def localRows (v : A.W) : Book (A.G v).Constraint :=
  union (Book.fixed Bool) (union
    (Book.sigma (A.occ v) fun j => prod (A.tests ((A.G v).edge j)) (Book.fixed Bool))
    (prod (A.charts v) (union (Book.fixed Unit) (A.localChecks v))))
def rows : Book (Program.Place A.G) := Book.sigma A.nodes A.localRows

def option {T : Type} (a : Book T) : Book (Option T) :=
  (union (Book.fixed Unit) a).transport {
    toFun := Sum.elim (fun _ => none) some
    invFun := fun p => p.elim (Sum.inl ()) Sum.inr
    left_inv := by rintro (_|_) <;> rfl
    right_inv := by rintro (_|_) <;> rfl }
def weights (v : A.W) : Book (Σ j : (A.G v).Occ, (A.G v).Idx j) :=
  Book.sigma (A.occ v) (A.idx v)
def cols : Book (Program.Column A.G) :=
  union (Book.fixed Unit) (union (Book.sigma A.blocks A.tests)
    (Book.sigma A.nodes fun v => prod (A.charts v) (option (A.weights v))))

def markLP (u : Program.Mark A.G) := Program.matrix A.G (Program.pin A.G u)
def marked (s : LP.Solver) (u : Program.Mark A.G) :=
  Poly.lift (Poly.optimalPoint s A.cols A.rows (A.markLP u))
def scalar (s : LP.Solver) := Poly.lift
  (Poly.optimalPoint s A.blocks A.scalarRows (Program.scalar A.G))

theorem criterion (s : LP.Solver) :
    Program.Rigid A.G ↔ (∀ u, ¬ Program.Witness A.G u (A.marked s u)) ∧
      (∀ t, ¬ 0 < Poly.eval (Program.scalar A.G t) (A.scalar s)) := by
  rw [Program.rigid_iff (fun u => Poly.maximal s A.cols A.rows (A.markLP u))
    (Poly.maximal s A.blocks A.scalarRows (Program.scalar A.G))]
  change (_ ∧ ∀ t, Program.present A.G t → ¬ Program.sumAt A.G (A.scalar s) t < 0) ↔ _
  simp only [Program.eval_scalar]
  refine and_congr_right' (forall_congr' fun t => ?_)
  by_cases h : Program.present A.G t <;> simp [h]

end Atlas
end Holant.Channel.Filtration
