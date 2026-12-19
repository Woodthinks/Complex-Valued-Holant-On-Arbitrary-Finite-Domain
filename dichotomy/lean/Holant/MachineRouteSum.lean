import Holant.MachineRouteJobs
import Holant.MachineSeparated

/-!
# Elimination with route constraints

Each test has bounded scope. The physical table is supported on the
registered support intersected with acceptance of all candidate routes.
The proof projects away the auxiliary tokens before summation.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Routing
open Encoding Transitions ClassicalSum
attribute [local instance] tupleSort Holant.ClassicalSum.Family.tupleEq

variable {d b w : ℕ}

structure Routed (w : ℕ) (K : Type) [Field K] (d b : ℕ) where
  P : Panel w
  base : P.row
  n : ℕ
  conditions : Fin n → Constraint P.S.D
  frame : P.choice → Option (Block P.wire K d b)

namespace Routed
variable {K : Type} [Field K] (R : Routed w K d b)

def data : Separated R.P.D K d b where
  U := R.P.U
  V := R.P.V
  W := R.P.W
  z := R.base
  n := R.n
  r := R.P.batch.jobs.length
  cs := R.conditions
  bs := R.P.jobs R.base
  frame := R.frame

abbrev scalar := ∑ x, Block.contraction (R.frame x)
abbrev sorts := Layout.sorts R.P.U.sort R.P.V.sort R.P.W.sort

variable [DecidableEq K]

def Good : Prop :=
  R.P.Local ∧
  (∀ y : R.P.row, Block.lines (R.frame (Layout.physical y)) (Layout.lines y) ≠ 0 ↔
     ∀ i, (R.conditions i).test y = true) ∧
  (∀ c, (∑ l, Block.lines (R.frame c) l) ≠ 0 →
    (Block.clear (R.frame c) ↔ ∀ j, (R.P.batch.trial j).accepts c)) ∧
  ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (φ : A →+* ℂ) (ρ : A →+* K)
    (C : ClassicalSum.Family R.P.D), Function.Injective φ ∧ RowTestSupply ρ ∧
    (∀ i, C.Valid φ ρ R.sorts (R.conditions i)) ∧
    (∀ q, (C.integral φ).Realizes ρ R.sorts (R.P.constraint R.base q).rel) ∧
    C.residue φ ρ R.sorts (fun y : R.P.row =>
      Block.lines (R.frame (Layout.physical y)) (Layout.lines y)) ∧
    C.residue φ ρ R.sorts (fun y : R.P.row => Block.contraction (R.frame (Layout.physical y)))

theorem correct (h : R.Good) : R.data.Valid := by
  obtain ⟨g,s,t,A,_,_,φ,ρ,C,hφ,v,a,b,l,p⟩ := h
  refine ⟨A,inferInstance,inferInstance,φ,ρ,C,hφ,v,a,?_,l,p,s,?_⟩
  · intro i
    exact ⟨R.P.sound R.base g (R.P.batch.jobs.get i),b _⟩
  · intro c j hc
    exact (t c hc).trans (R.P.project R.base c j).symm

end Routed

variable {X : Type} {enc : X → Word} {K : X → Type} [∀ x, Field (K x)]
variable {e : Index K} {m : ℕ} {R : ∀ x, Routed w (K x) d b}

structure Program (enc : X → Word) {K : X → Type} [∀ x, Field (K x)]
    (e : Index K) (R : ∀ x, Routed w (K x) d b) (m : ℕ) : Prop where
  routes : Presented enc (fun x => (R x).P) m
  base : Tape enc (fun x => (R x).P.S.row) (fun x => (R x).base)
  lines : Constraints enc (fun x => (R x).P.S) (fun x => (R x).conditions)
  entries : Blocks enc (fun x => (R x).P.U) (fun x => (R x).P.V) e (fun x => (R x).frame)

theorem Program.sum [∀ x, Fintype (K x)] [∀ x, DecidableEq (K x)]
    {p : X → ℕ} [∀ x, CharP (K x) (p x)] (h : Program enc e R m)
    (g : e.RingOps false (fun _ => True) enc) (hd : ∀ x, d < p x)
    (hw : ∀ x, w < p x) (hc : ∀ x, (R x).Good) :
    e.Item false (fun _ => True) enc (fun x => (R x).scalar) := by
  have a : LayoutData enc e (fun x => (R x).data) w :=
    ⟨h.routes.physical,h.routes.wires,h.routes.extra,h.base,h.lines,
      h.routes.checks h.base,h.entries⟩
  exact a.sum g hd (fun x i => lt_of_le_of_lt ((R x).P.card i) (hw x))
    (fun x i => ((R x).P.card i).trans (Nat.le_succ _)) (fun x => (R x).correct (hc x))

end Holant.Oracle.Routing
