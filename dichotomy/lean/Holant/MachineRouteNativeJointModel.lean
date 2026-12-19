import Holant.MachineRouteNativeActualModel
import Holant.MachineRouteJointReturn
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! The pure terminal model is the product of the very same boxed
visits read from the input. Its coefficient trace compares with the
guide's padded native entries along reciprocal wire charts. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace Holant.Oracle.Transfer.NativeActual

open Matrix Tour Chart Chart.Transfer ClassicalSum.Cycle ClassicalSum.Cycle.Transition Pauli.Route
open scoped Classical

variable {X I Ω K L : Type} {n b d r : ℕ} [Fintype Ω] [Field K] [Field L]
  {D : Local X I n b d K} {G : Guide n b} {x : X} {P : Pairing n}
  {M₀ : End n → Matrix (Fin r) (Fin r) K} (A : NativeActual D G x P M₀)
  (e : Fin d ≃ Ω × Ω) (j : K →+* L) (p : Tour.Path n)

theorem mapped_return :
    (A.unnumberedReturn e p).map j =
      Y (((A.sector (p.position 0)).submatrix e.symm e.symm).map j) *
        (List.ofFn fun i => (unnumberTransfer e (A.transfers p i)).map j).prod := by
  let num := (Matrix.reindexRingEquiv K (e.prodCongr e)).toRingHom
  let rest := (j.mapMatrix).comp num
  change rest (Y (A.sector (p.position 0)) * (List.ofFn (A.transfers p)).prod) = _
  rw [map_mul,map_list_prod,List.map_ofFn]
  have head : rest (Y (A.sector (p.position 0))) =
      Y (((A.sector (p.position 0)).submatrix e.symm e.symm).map j) := by
    ext a b
    exact map_mul j _ _
  exact congrArg (fun T => T * (List.ofFn fun i => (unnumberTransfer e (A.transfers p i)).map j).prod) head

variable {J : Type} [Fintype J] [DecidableEq J] {B : J → Type} [∀ i, Fintype (B i)]
  {P₀ : Matrix Ω Ω L} {Q : J → Matrix (Ω × Ω) (Ω × Ω) L}
  {U : Matrix Ω (JointFrame.Word B) L} {V : Matrix (JointFrame.Word B) Ω L}

theorem pure_return_of_joint_reads
    (h : JointFrame.Fits P₀ Q JointFrame.canonicalSlot U V) (i : J)
    (unit : (Fintype.card (JointFrame.Rest B i) : L) ≠ 0) (dim : (Fintype.card (B i) : L) ≠ 0)
    (projector : Fin (p.steps+1) → Matrix (Ω × Ω) (Ω × Ω) L)
    (frame : ∀ k,SlotLift (projector k) (B i))
    (M N : Fin (p.steps+1) → Matrix (B i) (B i) L)
    (mn : ∀ k,M k * N k = 1) (nm : ∀ k,N k * M k = 1)
    (startU : (frame 0).U = (h.routeSlot i unit).U) (startV : (frame 0).V = (h.routeSlot i unit).V)
    (anchor : ((A.sector (p.position 0)).submatrix e.symm e.symm).map j = projector 0)
    (box : ∀ k, (unnumberTransfer e (A.transfers p k)).map j =
      C ((frame k).bridge (frame (finRotate _ k)) (M k) (N k))
        ((frame (finRotate _ k)).bridge (frame k) (N k) (M k)))
    (S : Fin (p.steps+1) → Matrix (Fin r) (B i) L) (T : Fin (p.steps+1) → Matrix (B i) (Fin r) L)
    (support : ∀ k,T k * S k * M k = M k)
    (fit : ∀ k, ∃ c : L, c ≠ 0 ∧ (A.coefficients p k).map j = c • (S k * M k * T (finRotate _ k))) :
    Nonempty (A.PureReturnRead e j p) := by
  have read : (A.unnumberedReturn e p).map j = Y (projector 0) * (List.ofFn fun k =>
    C ((frame k).bridge (frame (finRotate _ k)) (M k) (N k))
      ((frame (finRotate _ k)).bridge (frame k) (N k) (M k))).prod := by
    rw [A.mapped_return e j,anchor,funext box]
  obtain ⟨model,pure,trace⟩ := h.native_cycle_model i unit dim projector frame M N mn nm startU startV read
  have coeff := Oracle.Transfer.projective_framed_cycle_nonzero M S T
    (fun k => (A.coefficients p k).map j) support fit
  rw [A.coefficient_trace_map j,map_ne_zero_iff j j.injective] at coeff
  refine ⟨⟨model,pure,?_⟩⟩
  rw [trace]
  exact coeff.symm


/-- The slot and its spectator at the cut come from one joint terminal
frame. Interior lifts can have different spectators. The two local tests
use the same ordered native matrix, before taking any products. -/
structure JointCycle where
  slots : Type
  [count : Fintype slots]
  [dec : DecidableEq slots]
  letters : slots → Type
  [finite : ∀ t, Fintype (letters t)]
  cut : slots
  project : Matrix Ω Ω L
  subspace : slots → Matrix (Ω × Ω) (Ω × Ω) L
  primal : Matrix Ω (JointFrame.Word letters) L
  dual : Matrix (JointFrame.Word letters) Ω L
  fitted : JointFrame.Fits project subspace JointFrame.canonicalSlot primal dual
  spectator : (Fintype.card (JointFrame.Rest letters cut) : L) ≠ 0
  dimension : (Fintype.card (letters cut) : L) ≠ 0
  chart : ∀ k : Fin (p.steps+1), SlotLift
    (((A.sector (p.position k)).submatrix e.symm e.symm).map j) (letters cut)
  head : (chart 0).U = (fitted.routeSlot cut spectator).U
  tail : (chart 0).V = (fitted.routeSlot cut spectator).V
  forward : Fin (p.steps+1) → Matrix (letters cut) (letters cut) L
  backward : Fin (p.steps+1) → Matrix (letters cut) (letters cut) L
  direct : ∀ k, forward k * backward k = 1
  reverse : ∀ k, backward k * forward k = 1
  visit : ∀ k, (unnumberTransfer e (A.transfers p k)).map j =
    C ((chart k).bridge (chart (finRotate _ k)) (forward k) (backward k))
      ((chart (finRotate _ k)).bridge (chart k) (backward k) (forward k))
  embed : Fin (p.steps+1) → Matrix (Fin r) (letters cut) L
  read : Fin (p.steps+1) → Matrix (letters cut) (Fin r) L
  retract : ∀ k, read k * embed k = 1
  coefficient : ∀ k, ∃ c : L, c ≠ 0 ∧ (A.coefficients p k).map j =
    c • (embed k * forward k * read (finRotate _ k))

theorem JointCycle.pureRead (h : A.JointCycle e j p) : Nonempty (A.PureReturnRead e j p) := by
  let _ := h.count
  let _ := h.dec
  let _ := h.finite
  exact A.pure_return_of_joint_reads e j p h.fitted h.cut h.spectator h.dimension
    (fun k => ((A.sector (p.position k)).submatrix e.symm e.symm).map j)
    h.chart h.forward h.backward h.direct h.reverse h.head h.tail rfl h.visit
    h.embed h.read (fun k => by rw [h.retract, Matrix.one_mul]) h.coefficient

/-- Only the permitted all-pure walks need reciprocal frame witnesses.
The reset tests follow from the transfer products. -/
theorem nativeTrace_of_joint_cycles
    (h : ∀ q : Tour.Path n, q.Proper → G.Permits q →
      (∀ i, A.pureAt q i) → Nonempty (A.JointCycle e j q)) :
    A.NativeTrace (numberedRegroup e) := by
  apply A.nativeTrace_of_pureReturns e j
  intro q hq hp ht
  exact Classical.choice (JointCycle.pureRead A e j q (Classical.choice (h q hq hp ht)))

theorem support_of_joint_cycles [DecidableEq K]
    (h : ∀ q : Tour.Path n, q.Proper → G.Permits q →
      (∀ i, A.pureAt q i) → Nonempty (A.JointCycle e j q)) :
    (∀ z ∈ P.walks M₀, z.value ≠ 0) ↔
      ∀ i, ((D.batchRegrouped G (numberedRegroup e)).trial i).accepts x := by
  exact A.support _ (A.nativeTrace_of_joint_cycles e j h)

end Holant.Oracle.Transfer.NativeActual
