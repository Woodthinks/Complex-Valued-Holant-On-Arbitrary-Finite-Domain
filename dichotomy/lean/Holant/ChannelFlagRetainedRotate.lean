import Holant.ChannelFlagRetainedProducts

/-! Product frame action for every retained set, including propagated pairs. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Pauli.Change.Ready.Retained
open Matrix Channel Bundle Finset
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  {f : Config D → ℂ} {h : Ready f} {s : Finset I}
  (r : h.Retained s)


variable [∀ i,DecidableEq (D i)]

abbrev sliceFrame (s : Finset I) (F : ∀ i,Op (D i)) :=
  kron (X := fun i : s => D i.val) (Y := fun i : s => D i.val) (fun i => F i.val)

theorem rotated (Q : h.Family) (z : Config D) (hz : f z ≠ 0)
    (F : ∀ i,Op (D i)) (x : Config D) :
    (kron F *ᵥ f) x =
      (sliceFrame s F *ᵥ r.registered Q z) (fun i => x i.val) *
      ∏ p : h.LeftOut s, moved Q F p.val (x p.val.val.1) (x p.val.val.2) := by
  let L : Slice D s → ℂ := fun a => (∏ i : s,F i.val (x i.val) (a i)) * r.registered Q z a
  let H : (∀ p : h.LeftOut s,h.Joint p.val) → ℂ :=
    fun a => ∏ p, term (s:=s) Q F x p (a p)
  have he : (kron F *ᵥ f) x = ∑ a : Slice D s × (∀ p : h.LeftOut s,h.Joint p.val),
      L a.1 * H a.2 := by
    rw [← r.letters.sum_comp]
    exact sum_congr rfl fun y _ => r.term_mul Q F z hz x y
  rw [he,Fintype.sum_prod_type,← pairs_sum Q F x]
  change (∑ a, ∑ b,L a * H b) = (∑ a,L a) * ∑ b,H b
  rw [Finset.sum_mul]
  exact sum_congr rfl fun _ _ => by rw [Finset.mul_sum]

theorem rotated_smul {c : ℂ} {h : Ready (c • f)} (r : h.Retained s)
    (Q : h.Family) (z : Config D) (hz : (c • f) z ≠ 0)
    (F : ∀ i,Op (D i)) (x : Config D) :
    (kron F *ᵥ f) x =
      (c⁻¹ * (sliceFrame s F *ᵥ r.registered Q z) (fun i => x i.val)) *
      ∏ p : h.LeftOut s, moved Q F p.val (x p.val.val.1) (x p.val.val.2) := by
  have hc := left_ne_zero_of_mul (show c * f z ≠ 0 from hz)
  rw [mul_assoc,← r.rotated Q z hz F x,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,
    inv_mul_cancel_left₀ hc]

end Holant.Pauli.Change.Ready.Retained
