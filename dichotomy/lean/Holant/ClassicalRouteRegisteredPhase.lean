import Holant.ClassicalRoutePhaseAction

/-! Any toral phase is projectively trivial on every registered position,
including positions reached through a sequence of pure pairs and wires. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed Holant.Channel.Filtration.Local
open Holant.Oracle.Propagation Gauge Corners
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}

theorem hit_witnessed (H : Pauli.Physical S) (hf : W.Flat f) (x : W.Point) (hx : W.hit f x) :
    W.witnessed x := least (W.starts f) (W.link f) (W.reachable f H hf.available) _ _ hx

theorem axisPhase_registered (A : W.Diagonal r) (H : Pauli.Physical S) (hf : W.Flat f)
    {v : V} (a : W.LabelsAt v) (t : Directions (r.localDirections v)) (i : W.Positions v)
    (h : W.hit f (W.point v a i)) : axisPhase A a t i = 1 := by
  have hm : (W.item ⟨v,i.1⟩).Marked (a i.1) i.2 := hit_witnessed H hf _ h
  have e : axisAngle A a t i = 0 :=
    (A ⟨v,i.1⟩).trivial_axis (a i.1) i.2 H hm (t i.1).property
  rw [axisPhase,e,angleGate,← rotateDiagonal_one (basisAt A a i)]
  congr 1
  funext x
  simp [angleUnit]

end Holant.Pauli.Sites.Selection
