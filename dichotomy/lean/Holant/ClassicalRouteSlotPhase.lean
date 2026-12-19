import Holant.ClassicalRoutePullbackHistory
import Holant.ClassicalRouteProjectivePull

/-! The two recorded physical endpoint phases are toral. A projectively
trivial incoming power on the other end of a wire remains trivial after
it is moved to the outgoing slot. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed Holant.Channel.Filtration.Local
open Slot.Toral
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection} {A : W.Diagonal r}

omit [DecidableEq D] in
theorem pointPhase_toral (θ : ∀ v, Directions (r.localDirections v)) (x : W.Point) :
    ∃ p ∈ weightSpace A x, pointPhase A θ x = angleGate (coordinates A x) p :=
  ⟨_,⟨_,(θ x.1.1 x.1.2).property,rfl⟩,rfl⟩

theorem exitPhase_toral (H : Pauli.Physical S) (w u θ : ∀ v, Directions (r.localDirections v))
    (ha : W.Dual r A) (x : W.Point) :
    ∃ p ∈ weightSpace A x, exitPhase A θ x = angleGate (coordinates A x) p := by
  obtain ⟨p,hp,he⟩ := pointPhase_toral (A := A) θ (W.peer x)
  obtain ⟨q,hq,eq⟩ := (peerMatrix_wire x).reverse.outgoing_phase H w u ha hp
  refine ⟨q,hq,?_⟩
  rw [exitPhase,he]
  simpa only [Matrix.transpose_transpose] using eq

omit [DecidableEq D] in
theorem exitPhase_scalar (θ : ∀ v, Directions (r.localDirections v)) (x : W.Point) (n : ℕ)
    {c : ℂ} (h : (pointPhase A θ (W.peer x))^n = c • 1) : (exitPhase A θ x)^n = c • 1 := by
  let U := peerMatrix x
  let P := pointPhase A θ (W.peer x)
  have hU := (peerMatrix_wire x).transpose_inverse
  have e : exitPhase A θ x * U = U * Pᵀ := by
    change U * Pᵀ * Uᵀ * U = _
    rw [Matrix.mul_assoc (U*Pᵀ),hU.2,Matrix.mul_one]
  have en := power_intertwiner e n
  rw [← Matrix.transpose_pow,h,Matrix.transpose_smul,Matrix.transpose_one,Matrix.mul_smul,Matrix.mul_one] at en
  have l := congrArg (fun M => M*Uᵀ) en
  have hU' : U*Uᵀ = 1 := hU.1
  simp only [Matrix.mul_assoc,Matrix.smul_mul,hU',Matrix.mul_one] at l
  exact l

end Holant.Pauli.Sites.Selection
