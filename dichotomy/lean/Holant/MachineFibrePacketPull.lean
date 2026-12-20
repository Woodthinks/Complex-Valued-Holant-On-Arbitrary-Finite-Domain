import Holant.MachineFibrePhysicalBounds
import Holant.MachineFibrePhysicalAnswer

/-! Restrict the physical packet reader and its solver to any readable
family of queries, keeping the packet ordinals and line values unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads
open Oracle Quadratic.Mixed.WeylNetwork
open scoped Classical

variable {X Y D : Type} [Fintype D] {enc : X → Word} {code : Y → Word} {S : X → Data D}
  {a w d m : ℕ} {K : X → Type} [∀ x,Field (K x)] {e : Oracle.Index K}
  {G : ∀ x,PhysicalLayout (S x) a} (P : HeadPacketReads enc e G w)
  (t : Y → X) (ht : Computes code (fun y => enc (t y)))

def read : HeadPacketReads (S := fun y => S (t y)) code (e.pull t) (fun y => G (t y)) w where
  count y := P.count (t y)
  width y := P.width (t y)
  line y := P.line (t y)
  readCount r k hr hk := P.readCount (t ∘ r) k (ht.read r hr) hk
  readLine r i j hr hk hj := P.readLine (t ∘ r) i j (ht.read r hr) hk hj

variable (c : P.Coefficients)

omit [Fintype D] in
theorem read_filled (y : Y) :
    (P.read t ht).filled (fun y => c (t y)) y = P.filled c (t y) := rfl

include ht in
theorem observed_filled (h : Reads enc G) (ops : e.RingOps false (fun _ => True) enc) :
    Source.Observed code (e.pull t) (fun y => (P.filled c (t y)).reg) :=
  (P.read t ht).observed (h.read t ht) (ops.read t ht)

omit [Fintype D] in
theorem filled_bounded (x : X) (degree : ∀ i,(G x).degree i ≤ d)
    (arity : ∀ v,Fintype.card ((S x).I v) ≤ m) :
    (P.filled c x).Bounded d (m * a) := by
  have h := (G x).skeleton_bounded (P.line x) degree arity
  exact ⟨h.width,h.short,h.small,h.few⟩

end Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads
