import Holant.MachineFibrePhysicalPackets
import Holant.MachineRegisterSolve

/-! One register packet and one incidence list serve both computations.
Only the coefficient at the full terminal key is queried. The retained
slice and the cycle matrices are extracted at the same anchor. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
namespace Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads
open Oracle Quadratic.Mixed.WeylNetwork Rigid
open scoped Classical
attribute [local instance] Quadratic.Mixed.portFinite Quadratic.Mixed.portDecidable

variable {X D : Type} [Fintype D] {enc : X → Word} {S : X → Data D} {a w : ℕ}
  {K : X → Type} [∀ x,Field (K x)] {e : Oracle.Index K} {G : ∀ x,PhysicalLayout (S x) a}
  (P : HeadPacketReads enc e G w)

abbrev Coefficients := ∀ x (i : Fin (P.fibre x).reg.v), (P.fibre x).Key i → K x

def filled (c : P.Coefficients) (x : X) : Fibre (K x) :=
  { P.fibre x with data := fun i r u v => c x i (r,u,v) }

variable (c : P.Coefficients)

def ReadCoefficients : Prop :=
  ∀ {Y : Type} {code : Y → Word} (t : Y → X) (i : ∀ y, Fin (P.fibre (t y)).reg.v)
    (z : ∀ y, (P.fibre (t y)).Key (i y)),
    Computes code (fun y => enc (t y)) → Counts code (fun y => (i y).val) →
    Oracle.Positions code (fun y => Source.order (P.fibre (t y)).reg (i y)) (fun y => (z y).1) →
    Oracle.Positions code (fun y => (P.fibre (t y)).leftOrder (i y)) (fun y => (z y).2.1) →
    Oracle.Positions code (fun y => (P.fibre (t y)).rightOrder (i y)) (fun y => (z y).2.2) →
    (e.pull t).Item false (fun _ => True) code (fun y => c (t y) (i y) (z y))

theorem filled_access (h : Reads enc G) (ops : e.RingOps false (fun _ => True) enc)
    (read : P.ReadCoefficients c) : Fibre.Access enc e (P.filled c) := by
  have sk := P.access h ops
  exact ⟨sk.wires,sk.gates,sk.width,sk.arity,sk.endAt,sk.length,sk.spins,sk.pairs,sk.source,
    sk.target,fun t i z ht hi hr hu hv => read t i z ht hi hr hu hv⟩

variable {Ω : X → Type} [∀ x,Field (Ω x)] [∀ x, Algebra (K x) (Ω x)]
  [∀ x,Fintype (K x)] [∀ x,IsAlgClosed (Ω x)] {p : X → ℕ}
  [∀ x, Fact (p x).Prime] [∀ x, CharP (K x) (p x)]

theorem answer {m : ℕ} (h : Reads enc G) (ops : e.RingOps false (fun _ => True) enc)
    (read : P.ReadCoefficients c)
    (cert : ∀ x,(P.filled c x).Valid w m (Ω x)) (hp : ∀ x,w < p x) :
    e.Item false (fun _ => True) enc (fun x => (P.filled c x).value) :=
  (P.filled_access c h ops read).answer cert (P.observed h ops) ops hp

end Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads
