import Holant.CookGraph
import Holant.MachineScan

/-! Polynomial-time presentations of directed multigraphs. The number of
vertices and every edge multiplicity are available in unary. -/

set_option autoImplicit false
namespace Holant.Oracle.Unary

variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word} {n : X → ℕ}

theorem square_sum (f : (x : X) → (Fin (n x) × Fin (n x)) → ℕ)
    (hn : Unary ε ok enc n)
    (p : ∀ {Y : Type} {code : Y → Word} (a : Y → X) (i j : (y : Y) → Fin (n (a y))),
      Builds ε ok code (fun y => enc (a y)) → Unary ε ok code (fun y => (i y).val) →
      Unary ε ok code (fun y => (j y).val) →
      Unary ε ok code (fun y => f (a y) (i y,j y))) :
    Unary ε ok enc (fun x => ∑ e, f x e) := by
  let m := fun y : Range n => n y.1
  have hi := index (ε := ε) (ok := ok) enc n
  have hj := index (ε := ε) (ok := ok) (atIndex enc n) m
  have h := p (fun y : Range m => y.1.1) (fun y => y.1.2) (fun y => y.2)
    ((Builds.base enc n).atBase m) (hi.atBase m) hj
  exact (sum (fun x i => ∑ j, f x (i,j)) hn
    (sum (fun y j => f y.1 (y.2,j)) (hn.atBase n) h)).cong
    (fun x => (Fintype.sum_prod_type (f x)).symm)

theorem sum_fixed {I : Type} [Fintype I] {f : X → I → ℕ}
    (p : ∀ i, Unary ε ok enc (fun x => f x i)) :
    Unary ε ok enc (fun x => ∑ i, f x i) := by
  classical
  have h (s : Finset I) : Unary ε ok enc (fun x => ∑ i ∈ s, f x i) := by
    induction s using Finset.induction_on with
    | empty => exact (const _ 0).cong (by simp)
    | insert i s e ih => exact ((p i).add ih).cong (by simp [e])
  exact h _

end Holant.Oracle.Unary

namespace Holant.Cook
open Oracle Encoding

variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word}

theorem Explicit.read {Y : Type} {code : Y → Word} {t : X → Task}
    (h : Explicit ε ok enc t) (a : Y → X) (ha : Builds ε ok code (fun y => enc (a y))) :
    Explicit ε ok code (fun y => t (a y)) :=
  ⟨h.vertices.read a ha,h.request.read a ha,
    fun b i j hb hi hj => h.forbidden (fun z => a (b z)) i j (ha.read b hb) hi hj⟩

namespace MultiGraph

def total (G : MultiGraph) := ∑ e : Fin G.n × Fin G.n, G.edge e.1 e.2

structure Available (ε : Bool) (ok : Answer → Prop) {X : Type} (enc : X → Word)
    (G : X → MultiGraph) : Prop where
  order : Unary ε ok enc (fun x => (G x).n)
  entries : ∀ {Y : Type} {code : Y → Word} (a : Y → X)
    (i j : (y : Y) → Fin (G (a y)).n),
    Builds ε ok code (fun y => enc (a y)) →
    Unary ε ok code (fun y => (i y).val) → Unary ε ok code (fun y => (j y).val) →
    Unary ε ok code (fun y => (G (a y)).edge (i y) (j y))

namespace Available
variable {G : X → MultiGraph} (h : Available ε ok enc G)
include h

theorem read {Y : Type} {code : Y → Word} (a : Y → X)
    (ha : Builds ε ok code (fun y => enc (a y))) :
    Available ε ok code (fun y => G (a y)) :=
  ⟨h.order.read a ha,fun b i j hb hi hj =>
    h.entries (fun z => a (b z)) i j (ha.read b hb) hi hj⟩

theorem total : Unary ε ok enc (fun x => (G x).total) :=
  Unary.square_sum (fun x e => (G x).edge e.1 e.2) h.order h.entries

theorem encode : Builds ε ok enc (fun x => MultiGraph.encode (G x)) := by
  let n := fun x => (G x).n
  let m := fun y : Range n => n y.1
  have hi := Unary.index (ε := ε) (ok := ok) enc n
  have hj := Unary.index (ε := ε) (ok := ok) (atIndex enc n) m
  have p := h.entries (fun y : Range m => y.1.1) (fun y => y.1.2) (fun y => y.2)
    ((Builds.base enc n).atBase m) (hi.atBase m) hj
  exact Builds.field h.order (Builds.collect_vector
    (fun x i => vector (fun j => unary ((G x).edge i j))) h.order
    (Builds.collect_vector (fun y j => unary ((G y.1).edge y.2 j)) (h.order.atBase n) p))

end Available
end MultiGraph
end Holant.Cook
