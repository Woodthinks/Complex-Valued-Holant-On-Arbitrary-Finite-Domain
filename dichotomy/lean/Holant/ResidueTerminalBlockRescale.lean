import Holant.ChannelFlagRetainedAxis

/-! Product weights on the discarded coordinates can be absorbed at
the two ends of each pair over any coefficient field. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Pauli.Change.Ready.Retained
open Matrix Channel Bundle Finset
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)]
  {f : Config D → ℂ} {h : Ready f} {s : Finset I} (r : h.Retained s)

include r in
theorem product_positions {k : Type} [CommMonoid k] (z : I → k) :
    ∏ i,z i = (∏ i : s,z i.val) *
      ∏ p : h.LeftOut s,z p.val.val.1 * z p.val.val.2 := by
  rw [← r.position.prod_comp z,Fintype.prod_sum_type,Fintype.prod_prod_type]
  apply congrArg (_ * ·)
  exact prod_congr rfl fun p _ => by rw [Fintype.prod_bool,mul_comm]; rfl

include r in
theorem rescale_pair_factors {k R : Type} [Field k] (ρ : R → k)
    (raw : Config D → R) (value : Config D → k)
    (S : (Slice D s → R) → Prop)
    (T : (∀ p : h.LeftOut s, Matrix (D p.val.val.1) (D p.val.val.2) R) → Prop)
    (rows : ∃ (reg : Slice D s → R)
      (N : ∀ p : h.LeftOut s,Matrix (D p.val.val.1) (D p.val.val.2) R),
      (∀ x : Config D,ρ (raw x) = ρ (reg (fun i => x i.val)) *
        ∏ p : h.LeftOut s,(N p).map ρ (x p.val.val.1) (x p.val.val.2)) ∧
      S reg ∧ T N ∧ ∀ p : h.LeftOut s,(N p).map ρ ≠ 0)
    (weighted : ∃ (c : kˣ) (g : ∀ i,D i → kˣ),
      (∀ x : Config D,value x = ((c : k) * ∏ i,(g i (x i) : k)) * ρ (raw x)) ∧
      ∀ i ∈ s,∀ u,g i u = 1) :
    ∃ (c : kˣ) (reg : Slice D s → R)
      (pair : ∀ p : h.LeftOut s,Matrix (D p.val.val.1) (D p.val.val.2) k),
      (∀ x : Config D,value x =
        (c : k) * (ρ (reg (fun i => x i.val)) *
          ∏ p : h.LeftOut s,pair p (x p.val.val.1) (x p.val.val.2))) ∧
      S reg ∧ ∀ p : h.LeftOut s,pair p ≠ 0 := by
  obtain ⟨reg,N,formula,source,_,pairLive⟩ := rows
  obtain ⟨c,g,native,retained⟩ := weighted
  let pair (p : h.LeftOut s) : Matrix (D p.val.val.1) (D p.val.val.2) k :=
    fun x y => (g p.val.val.1 x : k) * (N p).map ρ x y * (g p.val.val.2 y : k)
  refine ⟨c,reg,pair,?_,source,?_⟩
  · intro x
    rw [native,formula]
    have all := r.product_positions (fun i => (g i (x i) : k))
    have kept : (∏ i : s,(g i.val (x i.val) : k)) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      rw [retained i.val i.property]
      rfl
    rw [kept,one_mul] at all
    rw [all]
    simp only [pair,Finset.prod_mul_distrib]
    ring
  · intro p zero
    apply pairLive p
    ext x y
    have eq := congrFun (congrFun zero x) y
    change (g p.val.val.1 x : k) * (N p).map ρ x y * (g p.val.val.2 y : k) = 0 at eq
    exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (g p.val.val.2 y).ne_zero)).resolve_left
      (g p.val.val.1 x).ne_zero

end Holant.Pauli.Change.Ready.Retained
