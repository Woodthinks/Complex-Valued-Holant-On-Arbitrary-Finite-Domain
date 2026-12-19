import Holant.ScalarCoverPairing

/-! A retained cover wire uses the marked calibrated packet of its
original head incidence, sector and axis. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Conditional Slot Change Assembly Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed)
  {Ω : Type} {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied W f v)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))
  (hal : Aligned N.sides pin)

def axisHeadPoint (e : AxisWire (W:=W) (pin:=pin) (Ω:=Ω)) : W.Point :=
  ⟨headAt pin e.1.2,B.coverSector x e.1,e.2⟩

include h in
theorem axisHeadPoint_eq (e : AxisWire (W:=W) (pin:=pin) (Ω:=Ω)) :
    B.axisEndPoint edge x (e,false) = B.axisHeadPoint x e := by
  have hp : (B.axisEndPoint edge x (e,false)).1 = headAt pin e.1.2 :=
    pin.injective ((B.axisEndPoint_pin edge x (e,false)).trans (pin.apply_symm_apply _).symm)
  have aux (p q : W.Point) (he : p.1 = q.1) (hb : HEq p.2.1 q.2.1) (ha : HEq p.2.2 q.2.2) : p = q := by
    rcases p with ⟨p,j,i⟩
    rcases q with ⟨q,k,l⟩
    change p = q at he
    subst q
    exact congrArg (Sigma.mk p) (Prod.ext (eq_of_heq hb) (eq_of_heq ha))
  exact aux _ _ hp (B.axisEndPoint_sector edge x h (e,false)) (B.axisEndPoint_axis edge x (e,false))

include h hal in
theorem kept_head_witness (H : Holant.Pauli.Physical S) (avail : ∀ v, Available (N.P v) S (f v))
    (e : B.KeptWire edge x) : W.witnessed (B.axisHeadPoint x e.val) := by
  let s := (e.val,false)
  let p := (B.axisPin edge).symm s
  have hp : B.axisPin edge p = s := (B.axisPin edge).apply_symm_apply s
  have hr : B.axisRetained edge x (B.axisPin edge p).1 := by
    rw [hp]
    exact e.property
  have hm := W.contains f H avail p.1.2 (x p.1.1 p.1.2).val
    ((B.axisRetained_row edge x h hal p.1 p.2).mp hr)
  have hc := (W.keep_iff p.1.2 (x p.1.1 p.1.2).val p.2).mp hm
  change W.witnessed (B.axisEndPoint edge x s) at hc
  rwa [B.axisHeadPoint_eq edge x h] at hc


include h hal in
theorem kept_axis_incidence (u : Ω × V) (i : retained x u) :
    let e := (B.axisPin edge ⟨u,i.val⟩).1
    let p := W.point u.2 (x u.1 u.2).val i.val
    if (B.axisPin edge ⟨u,i.val⟩).2 then
      ∃ M, W.Wire (B.axisHeadPoint x e) p M
    else p = B.axisHeadPoint x e := by
  let q : AxisEnds (W:=W) (Ω:=Ω) := ⟨u,i.val⟩
  let a := B.axisPin edge q
  have hq : B.axisEndPoint edge x a = axisPoint x q :=
    congrArg (axisPoint x) ((B.axisPin edge).symm_apply_apply q)
  change (if a.2 then ∃ M, W.Wire (B.axisHeadPoint x a.1) (axisPoint x q) M
    else axisPoint x q = B.axisHeadPoint x a.1)
  cases hb : a.2
  · change axisPoint x q = B.axisHeadPoint x a.1
    have ha : a = (a.1,false) := Prod.ext rfl hb
    exact hq.symm.trans ((congrArg (B.axisEndPoint edge x) ha).trans (B.axisHeadPoint_eq edge x h a.1))
  · change ∃ M, W.Wire (B.axisHeadPoint x a.1) (axisPoint x q) M
    obtain ⟨M,hM⟩ := B.axisEndPoint_wire edge x h hal a.1 false
    have ha : (a.1,true) = a := Prod.ext rfl hb.symm
    have ht : B.axisEndPoint edge x (a.1,true) = axisPoint x q :=
      (congrArg (B.axisEndPoint edge x) ha).trans hq
    rw [← B.axisHeadPoint_eq edge x h a.1,← ht]
    exact ⟨M,hM⟩
end Holant.Pauli.Sites.Selection.Plan.Viewed
