import Holant.ChannelFlagRetainedAxis

/-! The two-sided local action on pure-pair factors. -/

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


theorem matrix_change {X Y : Type} [Fintype X] [Fintype Y]
    (F : Op X) (G : Op Y) (M : Matrix X Y ℂ) (x : X) (y : Y) :
    (F * M * Gᵀ) x y =
    ∑ a : X × Y, (F x a.1 * G y a.2) * M a.1 a.2 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply,Finset.sum_mul,Matrix.transpose_apply]
  exact sum_congr rfl fun i _ => mul_right_comm _ _ _

variable [∀ i, DecidableEq (D i)] (Q : h.Family) (F : ∀ i, Op (D i))

abbrev moved (p : h.Pairs) :=
  F p.val.1 * (Q p).W * (F p.val.2)ᵀ

def term (x : Config D) (p : h.LeftOut s) (t : h.Joint p.val) : ℂ :=
  (F p.val.val.1 (x p.val.val.1) t.1 * F p.val.val.2 (x p.val.val.2) t.2) *
    (Q p.val).W t.1 t.2

theorem pairs_sum (x : Config D) :
    (∑ a : ∀ p : h.LeftOut s,h.Joint p.val, ∏ p, term (s:=s) Q F x p (a p)) =
    ∏ p : h.LeftOut s, moved Q F p.val (x p.val.val.1) (x p.val.val.2) := by
  rw [← Fintype.prod_sum]
  exact prod_congr rfl fun p _ => (matrix_change _ _ _ _ _).symm

theorem term_mul (z : Config D) (hz : f z ≠ 0) (x y : Config D) :
    kron F x y * f y =
      ((∏ i : s,F i.val (x i.val) ((r.letters y).1 i)) *
        r.registered Q z (r.letters y).1) *
        ∏ p : h.LeftOut s,term Q F x p ((r.letters y).2 p) := by
  change (∏ i, F i (x i) (y i)) * f y = _
  rw [r.product Q z hz y,r.all_positions (fun i => F i (x i) (y i)),mul_mul_mul_comm]
  congr 1
  exact (prod_mul_distrib (s:=univ)
    (f:=fun p : h.LeftOut s => F p.val.val.1 (x p.val.val.1) (y p.val.val.1) *
      F p.val.val.2 (x p.val.val.2) (y p.val.val.2))
    (g:=fun p => (Q p.val).W (y p.val.val.1) (y p.val.val.2))).symm

end Holant.Pauli.Change.Ready.Retained
