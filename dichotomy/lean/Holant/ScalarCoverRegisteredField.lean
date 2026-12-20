import Holant.ScalarCoverRegisteredActual
import Holant.MachineRouteNativeActualData
import Holant.MachineRouteSpinSupport
import Holant.MachineRouteSpinFrames

/-! Assemble the registered field of the numerical guide from actual
visit reads and the live normalized retained contraction. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed

open Matrix Channel Cook.Directed Change Slot.Array Many.Local Oracle.Tour
open ClassicalSum.Cycle ClassicalSum.Cycle.Transition
open Oracle.Chart.Transfer Channel.Filtration.Link
open Channel.Filtration.Physical (Input)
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
  {n : ℕ} (formal : AxisWire (W:=W) (pin:=pin) (Ω:=Unit) ↪ Fin n)
  (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)
  {k : Type} [Field k] (ν : Descent.Place k) (table : IntegralRetainedTable ν x)
  {A₀ : Type} [Fintype A₀] [DecidableEq A₀]
  (spin : ∀ e, B.numberedRetainedCarrier edge x (B.orderedRetainedNumber edge x formal) e ↪ A₀)
  (H : Pauli.Physical S) (hf : W.Flat f)
  {X J K : Type} [Field K] {b d a : ℕ}
  {L : Oracle.Transfer.Local X J n b d K} {guide : Guide n b} {z : X}
  (actual : Oracle.Transfer.ActualVisits L guide z)
  (e : Fin d ≃ D × D) (j : K →+* k)

structure RegisteredVisitRead (s t : End n) (M : Matrix A₀ A₀ k) where
  source : W.Formal
  target : W.Formal
  visit : W.NumberedVisit he source target
  source_number : B.singleCopyEnd edge formal source = s
  target_number : B.singleCopyEnd edge formal target = t
  g₀ : Route.Coordinates (D × D) ℂ
  g₁ : Route.Coordinates (D × D) ℂ
  left : let u := visit.vertex
    let v := visit.enter
    let label := (x () u).val
    Along ν (g₀.U * W.firstSpace u v label * g₀.V)
      (((actual.sector s).submatrix e.symm e.symm).map j)
  right : let u := visit.vertex
    let v := visit.enter
    let w := visit.exit
    let label := (x () u).val
    let Q := W.visitRows H hf he u v w visit.different
    Along ν (g₁.U * W.edgeSectors (W.oppositeFormal he ⟨⟨u,w.1⟩,w.2⟩) (Q.b label) * g₁.V)
      (((actual.sector t).submatrix e.symm e.symm).map j)
  transfer : let u := visit.vertex
    let v := visit.enter
    let w := visit.exit
    let Q := W.visitRows H hf he u v w visit.different
    Along ν (g₀.reframe g₁ (Q.maps (x () u).val))
      ((Route.unnumberTransfer e (actual.transfer s t)).map j)
  nontrivial : 1 < (((actual.sector s).submatrix e.symm e.symm).map j).rank
  read : ∀ (q : CoverRetainedPair x T) (o : Bool),
    (⟨q.1,(retainedPairPort x T q o).val⟩ : AxisEnds (W:=W)) = ⟨((),visit.vertex),visit.enter⟩ →
    (⟨q.1,(retainedPairPort x T q (!o)).val⟩ : AxisEnds (W:=W)) = ⟨((),visit.vertex),visit.exit⟩ →
    Channel.Filtration.Link.Reads ν.A.subtype ν.reduce
      (B.paddedRetainedSource edge x h hal T (B.orderedRetainedNumber edge x formal) spin q o) M
  live : M ≠ 0

variable (active : Station n b → Prop)
  (native : End n → End n → Matrix A₀ A₀ k)
  (entry : End n → End n → Matrix (Fin a) (Fin a) K)
  (U : End n → Matrix (Fin a) A₀ k) (V₀ : End n → Matrix A₀ (Fin a) k)

theorem registered_field_of_visit_reads (shape : RetainedSource (T:=T) ν table)
    (support : (∑ y : B.KeptWord edge x,
      ∏ u : Unit × V, ν.reduce (table u (B.keptRow edge x h hal y u))) ≠ 0)
    (visits : ∀ s t, (∃ u v, guide.go u = some v ∧ u.1 = s ∧ v.1 = t) → actual.pure s t →
      B.RegisteredVisitRead edge x h hal he formal T ν spin H hf actual e j s t (native s t))
    (active_read : ∀ s t allowed pure,
      let R := visits s t allowed pure
      active (s,actual.label s) ↔ ¬ W.hit f (W.point R.visit.vertex (x () R.visit.vertex).val R.visit.enter))
    (frame : ∀ s t, actual.pure s t → V₀ s * U s * native s t = native s t)
    (entry_read : ∀ s t, actual.pure s t → ∃ c : k, c ≠ 0 ∧
      (entry s t).map j = c • (U s * native s t * V₀ t)) :
    ∀ p : Oracle.Tour.Path n, p.Proper → guide.Permits p →
      ¬ active (p.position 0,actual.label (p.position 0)) →
      (∀ i, actual.pure (p.position i) (p.position (finRotate _ i))) →
      (List.ofFn fun i => entry (p.position i) (p.position (finRotate _ i))).prod.trace ≠ 0 := by
  intro p proper permits inactive pure
  let src := p.position
  let dst (i : Fin (p.steps+1)) := p.position (finRotate _ i)
  let read (i : Fin (p.steps+1)) := visits (src i) (dst i) (permits i) (pure i)
  let site (i : Fin (p.steps+1)) := ((),(read i).visit.vertex)
  let first (i : Fin (p.steps+1)) := (read i).visit.enter
  let last (i : Fin (p.steps+1)) := (read i).visit.exit
  have enter (i : Fin (p.steps+1)) : B.coverFormalEnd edge formal ⟨site i,first i⟩ = src i :=
    (congrArg (B.singleCopyEnd edge formal) (read i).visit.source).trans (read i).source_number
  have exit (i : Fin (p.steps+1)) :
      Oracle.Tour.Pairing.flip (B.coverFormalEnd edge formal ⟨site i,last i⟩) = dst i := by
    let out : W.Formal := ⟨⟨(read i).visit.vertex,(read i).visit.exit.1⟩,(read i).visit.exit.2⟩
    change Oracle.Tour.Pairing.flip (B.singleCopyEnd edge formal out) = _
    rw [← B.singleCopyEnd_opposite edge x h hal he formal out]
    exact (congrArg (B.singleCopyEnd edge formal) (read i).visit.target).trans (read i).target_number
  have marked : first 0 ∈ retained x (site 0) := by
    apply B.retained_of_inactive edge x h hal (site 0) (first 0)
      (active := active (src 0,actual.label (src 0))) _ inactive
    rw [B.axisEndPoint_at edge x]
    exact active_read (src 0) (dst 0) (permits 0) (pure 0)
  have bond (i : Fin (p.steps+1)) : (T (site i)).ready.Bond (first i) (last i) := by
    obtain ⟨Q,hQ⟩ := actual.step (src i) (dst i) (permits i)
    have hStep := (Route.step_reindex e.symm hQ).map_field j
    exact W.visitRows_bond_of_residue ν H hf he _ _ _ (read i).visit.different _ (T (site i)).ready
      (read i).g₀ (read i).g₁ (read i).left (read i).right (read i).transfer
      hStep (read i).nontrivial (pure i)
  have trace := B.registered_guide_trace_of_native_reads edge x h hal T ν table formal spin shape proper
    site first last bond enter exit marked (U ∘ src) (V₀ ∘ src) (fun i => native (src i) (dst i))
    (fun i => (read i).live) (fun i => frame (src i) (dst i) (pure i)) (fun i => (read i).read) support
  have de : (fun i j : Fin a => Classical.propDecidable (i = j)) =
      (inferInstance : DecidableEq (Fin a)) := Subsingleton.elim _ _
  rw [de] at trace
  let walk : Walk K := ⟨a,p.steps,fun i => entry (src i) (dst i)⟩
  have map_trace : (List.ofFn fun i => (entry (src i) (dst i)).map j).prod.trace =
      j (List.ofFn fun i => entry (src i) (dst i)).prod.trace := by
    change (walk.change j).value = j walk.value
    rw [Walk.value_correct,Walk.change_contraction,← Walk.value_correct]
  have framed : (List.ofFn fun i => (entry (src i) (dst i)).map j).prod.trace ≠ 0 := by
    exact (Oracle.Transfer.trace_of_projective_steps
      (fun i : Fin (p.steps+1) => U (src i) * native (src i) (dst i) * V₀ (dst i))
      (fun i => (entry (src i) (dst i)).map j)
      (fun i => entry_read (src i) (dst i) (pure i))).mpr trace
  intro zero
  exact framed (by rw [map_trace,zero,map_zero])

end Holant.Pauli.Sites.Selection.Plan.Viewed
