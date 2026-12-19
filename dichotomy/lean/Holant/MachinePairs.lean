import Holant.MachineOrientation
import Holant.MachineTourProgram
import Holant.MachinePairedValue

/-!
# Pure-cycle solver

Local mate and matrix-entry queries suffice to provide all the walk
data used by a block query. The walk product agrees exactly with the
original paired contraction, independently of its local orientations.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Tour
variable {X : Type} {enc : X → Word} {K : X → Type} {e : Index K}
variable {n d : X → ℕ} {P : ∀ x, Pairing (n x)}
variable {M : ∀ x, End (n x) → Matrix (Fin (d x)) (Fin (d x)) (K x)}

structure Pairs (enc : X → Word) {K : X → Type} (e : Index K) {n d : X → ℕ}
    (P : ∀ x, Pairing (n x))
    (M : ∀ x, End (n x) → Matrix (Fin (d x)) (Fin (d x)) (K x)) : Prop extends PairProgram enc P where
  dimension : Counts enc d
  entry : ∀ {Y : Type} {src : Y → Word} (r : Y → X) (s : ∀ y, End (n (r y)))
    (u v : ∀ y, Fin (d (r y))), Computes src (fun y => enc (r y)) →
    Counts src (fun y => (s y).1.val) → Tests src (fun y => (s y).2) →
    Counts src (fun y => (u y).val) → Counts src (fun y => (v y).val) →
    (e.pull r).Item false (fun _ => True) src (fun y => M (r y) (s y) (u y) (v y))

namespace Pairs
variable (h : Pairs enc e P M)
include h

theorem oriented : Matrices enc e (fun x => M x ∘ (P x).lead) where
  dimension := h.dimension
  entry r i u v hr hi hu hv :=
    h.entry r (fun y => (P (r y)).lead (i y)) u v hr
      (hi.cong (fun y => by rw [Pairing.lead_fst]))
      ((h.read r hr).choose (i := i) hi) hu hv

theorem walks : Walks enc e (fun x => (P x).walks (M x)) := h.along.walks h.oriented

theorem solve [∀ x, Field (K x)] (b : e.RingOps false (fun _ => True) enc)
    (q : ∀ x, End (n x) → Prop) [∀ x, DecidablePred (q x)]
    (hM : ∀ x s, M x ((P x).join s) = (M x s).transpose)
    (hq : ∀ x s, q x ((P x).join s) ↔ ¬q x s) :
    e.Item false (fun _ => True) enc (fun x => (P x).network (M x) (q x)) :=
  (h.walks.product b).cong (fun x => ((P x).trace_formula (M x) (q x) (hM x) (hq x)).symm)

end Pairs
end Holant.Oracle.Tour
