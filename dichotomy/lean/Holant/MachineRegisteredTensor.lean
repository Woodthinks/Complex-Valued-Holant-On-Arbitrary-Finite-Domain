import Holant.MachineRegisteredNormalized
import Holant.ChannelFlagRetainedRotate
import Holant.MachineFuseLeast

/-! Every omitted pure pair is acted on by two identities. Its norm
cancels, so a probe on the retained factor is a probe on the full
sector ket with the same normalized value. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace Holant.Pauli.Change.Ready.Retained
open Matrix Channel Bundle Quadratic Quadratic.Follows
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)] [∀ i,DecidableEq (D i)]
  {v : Config D → ℂ} {c : ℂ} {h : Ready (c • v)} {s : Finset I}
  (r : h.Retained s) (Q : h.Family) (z : Config D) (hz : (c • v) z ≠ 0)
  (M : ∀ i,Channel.Op (D i)) (away : ∀ i,i ∉ s → M i = 1)

include hz away in
theorem full_action (x : Config D) :
    (kron M *ᵥ v) x = (sliceFrame s M *ᵥ r.registered Q z) ((view D s).read x) *
      (c⁻¹ * r.pure Q ((view D sᶜ).read x)) := by
  rw [r.rotated_smul Q z hz M x,mul_comm c⁻¹,mul_assoc]
  refine congrArg (_ * ·) (congrArg (c⁻¹ * ·) (Finset.prod_congr rfl ?_))
  intro p _
  have out := fun t => p.property ((r.pairs p.val).mpr t)
  rw [moved,away _ p.property,away _ out,Matrix.one_mul,Matrix.transpose_one,Matrix.mul_one]
  rfl

include hz away in
theorem full_test (test : Follows (r.registered Q z) (r.mass Q • star (r.registered Q z))
    (sliceFrame s M)) :
    Follows v (dualOf v) (kron M) ∧
      dualOf v ⬝ᵥ (kron M *ᵥ v) =
        dualOf (r.registered Q z) ⬝ᵥ (sliceFrame s M *ᵥ r.registered Q z) := by
  have live : v ≠ 0 := by
    intro eq
    exact hz (by rw [eq,smul_zero,Pi.zero_apply])
  have hc := left_ne_zero_of_mul (show c * v z ≠ 0 from hz)
  let e := (view D s).split (view D sᶜ) rfl
  let w (y : Slice D sᶜ) := c⁻¹ * r.pure Q y
  have ket (x : Config D) : v x = r.registered Q z (e x).1 * w (e x).2 := by
    have read := r.product Q z hz x
    change c * v x = _ at read
    rw [← inv_mul_cancel_left₀ hc (v x),read,mul_left_comm]
    rfl
  have pair := Follows.tensor (M := kron M) (N := sliceFrame s M) e live ket
    (r.full_action Q z hz M away)
  have eq := dualOf_eq (r.norm Q hz) (r.mass Q) rfl
  exact ⟨pair.2 (eq.symm ▸ test),pair.1⟩

end Holant.Pauli.Change.Ready.Retained

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Change Assembly Quadratic Quadratic.Follows

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Cook.Directed.Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  (F : W.Registering) {f : Channel.Filtration.Physical.Input ℂ D I}
  (H : Pauli.Physical S) (avail : ∀ v,Available (N.P v) S (f v))
  (v : V) (a : W.LabelsAt v)

theorem full_product_test {c : ℂ} {hr : Ready (c • W.ketAt f v a)}
    (Q : hr.Family) {z : Config (W.Row v a)} (hz : (c • W.ketAt f v a) z ≠ 0)
    (M : ∀ i,Channel.Op (W.Row v a i)) (away : ∀ i,i ∉ W.retainedAt f v a → M i = 1)
    (line : ∀ i : W.retainedAt f v a,∃ j,
      (siteBasis F H avail v a i).T.lineProjector j *ᵥ Oracle.Chart.Weyl.flat (M i.val) =
        Oracle.Chart.Weyl.flat (M i.val)) :
    let r := W.compatibleSet f v a hr
    Follows (W.ketAt f v a) (dualOf (W.ketAt f v a)) (kron M) ∧
      dualOf (W.ketAt f v a) ⬝ᵥ (kron M *ᵥ W.ketAt f v a) =
        dualOf (r.registered Q z) ⬝ᵥ (Ready.Retained.sliceFrame (W.retainedAt f v a) M *ᵥ
          r.registered Q z) := by
  let r := W.compatibleSet f v a hr
  exact r.full_test Q z hz M away
    (least_test F H avail v a Q hz (fun i => M i.val) line)

end Holant.Pauli.Sites.Selection
