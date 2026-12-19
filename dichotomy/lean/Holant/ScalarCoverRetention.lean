import Holant.ScalarCoverAxes
import Holant.ChannelFlagWalkWire

/-! The endpoints read by a cover are the corresponding original wire
endpoints. Propagated registration is consequently constant on a wiring
edge, including a loop or an edge joining different copies. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed)
  {Ω : Type} [Fintype Ω] [DecidableEq Ω] {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied W f v)

abbrev axisPoint (p : AxisEnds (W:=W) (Ω:=Ω)) : W.Point :=
  W.point p.1.2 (x p.1.1 p.1.2).val p.2

abbrev axisEndPoint (s : AxisWire (W:=W) (pin:=pin) (Ω:=Ω) × Bool) : W.Point :=
  axisPoint x ((B.axisPin edge).symm s)

omit [Fintype Ω] [DecidableEq Ω] in
theorem axisEndPoint_pin (s : AxisWire (W:=W) (pin:=pin) (Ω:=Ω) × Bool) :
    pin (B.axisEndPoint edge x s).1 = (s.1.1.2,s.2) := by
  have hs := (B.axisPin edge).apply_symm_apply s
  exact congrArg (fun u : AxisWire (W:=W) (pin:=pin) (Ω:=Ω) × Bool => (u.1.1.2,u.2)) hs

omit [Fintype Ω] [DecidableEq Ω] in
theorem axisEndPoint_axis (s : AxisWire (W:=W) (pin:=pin) (Ω:=Ω) × Bool) :
    HEq (B.axisEndPoint edge x s).2.2 s.1.2 := by
  let p := (B.axisPin edge).symm s
  have hs : HEq ((B.axisPin edge p).1.2) s.1.2 :=
    (Sigma.mk.inj (congrArg Prod.fst ((B.axisPin edge).apply_symm_apply s))).2
  exact ((B.rename ⟨p.1.2,p.2.1⟩).on_axis p.2.2).symm.trans hs

variable (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))

omit [Fintype Ω] [DecidableEq Ω] in
include h in
theorem axisEndPoint_sector (s : AxisWire (W:=W) (pin:=pin) (Ω:=Ω) × Bool) :
    HEq (B.axisEndPoint edge x s).2.1 (B.coverSector x s.1.1) := by
  let p := (B.axisPin edge).symm s
  have aux (a d : Ω × C) (ha : a = d) : HEq (B.coverSector x a) (B.coverSector x d) := by
    subst d
    rfl
  exact ((B.rename ⟨p.1.2,p.2.1⟩).on_block _).symm.trans
    ((heq_of_eq (B.coverBlock edge x h p.1 p.2.1)).trans
       (aux _ _ (congrArg (fun u => u.1.1) ((B.axisPin edge).apply_symm_apply s))))

omit [DecidableEq D] in
private theorem axisPoint_ext (p q : W.Point) (he : p.1 = q.1)
    (hb : HEq p.2.1 q.2.1) (hi : HEq p.2.2 q.2.2) : p = q := by
  rcases p with ⟨p,j,i⟩
  rcases q with ⟨q,k,l⟩
  change p = q at he
  subst q
  exact congrArg (Sigma.mk p) (Prod.ext (eq_of_heq hb) (eq_of_heq hi))

variable (hal : Aligned N.sides pin)

omit [Fintype Ω] [DecidableEq Ω] in
include h hal in
theorem axisEndPoint_wire (e : AxisWire (W:=W) (pin:=pin) (Ω:=Ω)) (b : Bool) :
    ∃ M, W.Wire (B.axisEndPoint edge x (e,b)) (B.axisEndPoint edge x (e,!b)) M := by
  let p := B.axisEndPoint edge x (e,b)
  let q := B.axisEndPoint edge x (e,!b)
  obtain ⟨M,w⟩ := W.to_peer p
  have hp : pin (W.peer p).1 = pin q.1 := by
    rw [w.ends hal]
    change ((pin (B.axisEndPoint edge x (e,b)).1).1, !(pin (B.axisEndPoint edge x (e,b)).1).2) =
      pin (B.axisEndPoint edge x (e,!b)).1
    rw [B.axisEndPoint_pin edge x (e,b),B.axisEndPoint_pin edge x (e,!b)]
  have hj := (w.coordinates.1.symm.trans (B.axisEndPoint_sector edge x h (e,b))).trans
    (B.axisEndPoint_sector edge x h (e,!b)).symm
  have hi := (w.coordinates.2.symm.trans (B.axisEndPoint_axis edge x (e,b))).trans
    (B.axisEndPoint_axis edge x (e,!b)).symm
  have he := axisPoint_ext (W.peer p) q (pin.injective hp) hj hi
  change ∃ M, W.Wire p q M
  rw [← he]
  exact ⟨M,w⟩

def axisRetained (e : AxisWire (W:=W) (pin:=pin) (Ω:=Ω)) : Prop :=
  W.hit f (B.axisEndPoint edge x (e,false))

omit [Fintype Ω] [DecidableEq Ω] in
include h hal in
theorem axisRetained_end (s : AxisWire (W:=W) (pin:=pin) (Ω:=Ω) × Bool) :
    B.axisRetained edge x s.1 ↔ W.hit f (B.axisEndPoint edge x s) := by
  obtain ⟨e,_|_⟩ := s
  · rfl
  obtain ⟨M,w⟩ := B.axisEndPoint_wire edge x h hal e false
  exact w.hit f

omit [Fintype Ω] [DecidableEq Ω] in
include h hal in
theorem axisRetained_row (u : Ω × V) (i : W.Positions u.2) :
    B.axisRetained edge x (B.axisPin edge ⟨u,i⟩).1 ↔ i ∈ W.retainedAt f u.2 (x u.1 u.2).val := by
  rw [B.axisRetained_end edge x h hal]
  change W.hit f (axisPoint x ((B.axisPin edge).symm (B.axisPin edge ⟨u,i⟩))) ↔ _
  rw [Equiv.symm_apply_apply]
  exact (W.retained_iff f u.2 (x u.1 u.2).val i).symm

end Holant.Pauli.Sites.Selection.Plan.Viewed
