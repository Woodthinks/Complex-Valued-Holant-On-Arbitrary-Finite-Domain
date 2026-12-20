import Holant.ScalarCoverRegisteredRouteSource
import Holant.ClassicalRouteActualHistory

/-! The physical numbered visits of a guide path are the visits of the
one-copy cover represented by its final occupied tables. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed

open Matrix Channel Cook.Directed Change Slot.Array Many.Local Oracle.Tour
open Channel.Filtration.Physical (Input)
open Channel.Filtration.Link
open Holant.Pauli.Torus
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed) {f : Input ℂ D I}
  (edge : C → Equiv.Perm Unit) (x : Unit → ∀ v, Occupied W f v)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))
  (hal : Aligned N.sides pin) (he : ∀ p,N.e p = Equiv.refl D)

def singleCopyAxis (W : N.Selection) : W.Formal ≃ AxisEnds (W:=W) (Ω:=Unit) where
  toFun s := ⟨((),s.1.1),⟨s.1.2,s.2⟩⟩
  invFun q := ⟨⟨q.1.2,q.2.1⟩,q.2.2⟩
  left_inv := by rintro ⟨⟨v,i⟩,a⟩; rfl
  right_inv := by rintro ⟨⟨⟨⟩,v⟩,i,a⟩; rfl

def singleCopyAxisWire (W : N.Selection) (pin : (Σ v,I v) ≃ C × Bool) :
    AxisWire (W:=W) (pin:=pin) (Ω:=Unit) ≃ (Σ c : C,(W.item (headAt pin c)).L.I) where
  toFun s := ⟨s.1.2,s.2⟩
  invFun s := ⟨((),s.1),s.2⟩
  left_inv := by rintro ⟨⟨⟨⟩,c⟩,i⟩; rfl
  right_inv := by rintro ⟨c,i⟩; rfl

def singleCopyNumber {m a : ℕ} (wire : C ≃ Fin m)
    (slot : ∀ c, (W.item (headAt pin c)).L.I ↪ Fin a) :
    AxisWire (W:=W) (pin:=pin) (Ω:=Unit) ↪ Fin (m*a) :=
  (singleCopyAxisWire W pin).toEmbedding.trans (formalAxisEmbedding wire slot)

variable {n : ℕ} (formal : AxisWire (W:=W) (pin:=pin) (Ω:=Unit) ↪ Fin n)

abbrev singleCopyEnd (s : W.Formal) : End n :=
  B.coverFormalEnd edge formal (singleCopyAxis W s)

theorem singleCopyEnd_number {m a : ℕ} (wire : C ≃ Fin m)
    (slot : ∀ c, (W.item (headAt pin c)).L.I ↪ Fin a) (s : W.Formal) :
    let p := B.singleCopyEnd edge (singleCopyNumber (W:=W) (pin:=pin) wire slot) s
    (finProdFinEquiv.symm p.1,p.2) =
      ((wire (pin s.1).1,slot (pin s.1).1 ((B.rename s.1).axis s.2)),(pin s.1).2) := by
  obtain ⟨⟨v,i⟩,j⟩ := s
  apply Prod.ext
  · exact finProdFinEquiv.symm_apply_apply _
  · rfl

include h hal in
theorem singleCopyEnd_opposite (s : W.Formal) :
    B.singleCopyEnd edge formal (W.oppositeFormal he s) =
      Oracle.Tour.Pairing.flip (B.singleCopyEnd edge formal s) := by
  let q := B.axisPin edge (singleCopyAxis W s)
  let t := (q.1,!q.2)
  obtain ⟨M,w⟩ := B.axisEndPoint_wire edge x h hal q.1 q.2
  have e := congrArg formalAt (w.indices he)
  have src : formalAt (B.axisEndPoint edge x q) = s :=
    (congrArg formalAt (B.axisEndPoint_at edge x (singleCopyAxis W s))).trans
      ((singleCopyAxis W).symm_apply_apply s)
  change W.oppositeFormal he (formalAt (B.axisEndPoint edge x q)) = formalAt (B.axisEndPoint edge x t) at e
  rw [src] at e
  have dst : singleCopyAxis W (formalAt (B.axisEndPoint edge x t)) = (B.axisPin edge).symm t :=
    (singleCopyAxis W).apply_symm_apply ((B.axisPin edge).symm t)
  have ends : B.axisPin edge (singleCopyAxis W (W.oppositeFormal he s)) = t := by
    rw [e,dst,Equiv.apply_symm_apply]
  exact congrArg (fun q : AxisWire (W:=W) (pin:=pin) (Ω:=Unit) × Bool => (formal q.1,q.2)) ends

variable (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)
  {k : Type} [Field k] (ν : Descent.Place k) (table : IntegralRetainedTable ν x)
  {A₀ : Type} [Fintype A₀] [DecidableEq A₀]
  (spin : ∀ e, B.numberedRetainedCarrier edge x (B.orderedRetainedNumber edge x formal) e ↪ A₀)

theorem registered_trace_numbered_visits (shape : RetainedSource (T:=T) ν table)
    {p : Oracle.Tour.Path n} (proper : p.Proper)
    (slot : Fin (p.steps+1) → W.Formal)
    (number : ∀ i, B.singleCopyEnd edge formal (slot i) = p.position i)
    (visit : ∀ i, W.NumberedVisit he (slot i) (slot (finRotate _ i)))
    (bond : ∀ i, (T ((),(visit i).vertex)).ready.Bond (visit i).enter (visit i).exit)
    {active : Prop}
    (active_at_start : active ↔ ¬ W.hit f (W.point (visit 0).vertex (x () (visit 0).vertex).val (visit 0).enter))
    (inactive : ¬active)
    {Y : Type} [Fintype Y] (U : Fin (p.steps+1) → Matrix Y A₀ k) (V₀ : Fin (p.steps+1) → Matrix A₀ Y k)
    (native : Fin (p.steps+1) → Matrix A₀ A₀ k)
    (live : ∀ i, native i ≠ 0) (frame : ∀ i, V₀ i * U i * native i = native i)
    (read : ∀ i (q : CoverRetainedPair x T) (b : Bool),
      (⟨q.1,(retainedPairPort x T q b).val⟩ : AxisEnds (W:=W)) = ⟨((),(visit i).vertex),(visit i).enter⟩ →
      (⟨q.1,(retainedPairPort x T q (!b)).val⟩ : AxisEnds (W:=W)) = ⟨((),(visit i).vertex),(visit i).exit⟩ →
      Channel.Filtration.Link.Reads ν.A.subtype ν.reduce
        (B.paddedRetainedSource edge x h hal T (B.orderedRetainedNumber edge x formal) spin q b) (native i))
    (support : (∑ y : B.KeptWord edge x,
      ∏ u : Unit × V, ν.reduce (table u (B.keptRow edge x h hal y u))) ≠ 0) :
    (List.ofFn fun i => U i * native i * V₀ (finRotate _ i)).prod.trace ≠ 0 := by
  let site (i : Fin (p.steps+1)) := ((),(visit i).vertex)
  let left (i : Fin (p.steps+1)) := (visit i).enter
  let right (i : Fin (p.steps+1)) := (visit i).exit
  have enter (i : Fin (p.steps+1)) : B.coverFormalEnd edge formal ⟨site i,left i⟩ = p.position i :=
    (congrArg (B.singleCopyEnd edge formal) (visit i).source).trans (number i)
  have exit (i : Fin (p.steps+1)) : Oracle.Tour.Pairing.flip (B.coverFormalEnd edge formal ⟨site i,right i⟩) =
      p.position (finRotate _ i) := by
    let out : W.Formal := ⟨⟨(visit i).vertex,(visit i).exit.1⟩,(visit i).exit.2⟩
    change Oracle.Tour.Pairing.flip (B.singleCopyEnd edge formal out) = _
    rw [← B.singleCopyEnd_opposite edge x h hal he formal out]
    exact (congrArg (B.singleCopyEnd edge formal) (visit i).target).trans (number (finRotate _ i))
  have start : left 0 ∈ retained x (site 0) := by
    apply B.retained_of_inactive edge x h hal (site 0) (left 0) (active := active) _ inactive
    rw [B.axisEndPoint_at edge x]
    exact active_at_start
  exact B.registered_guide_trace_of_native_reads edge x h hal T ν table formal spin shape proper
    site left right bond enter exit start U V₀ native live frame read support

end Holant.Pauli.Sites.Selection.Plan.Viewed
