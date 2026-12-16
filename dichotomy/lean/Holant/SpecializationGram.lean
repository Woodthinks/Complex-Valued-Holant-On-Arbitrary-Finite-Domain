import Holant.SpecializationRank
import Holant.ChannelBlockSum
import Holant.ChannelSectorEmbed

/-! Algebraic specialization preserves a strict failure of product
factorization, as witnessed by a single reshaped two-by-two minor. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Specialization
open Channel Channel.Register Filter Matrix
open scoped Kronecker
variable {X Y : Type}

theorem product_minors (M : Op (X × Y)) : ProductOperator M ↔
    ∀ a b c d : X × Y, M a b * M c d =
      M (a.1,c.2) (b.1,d.2) * M (c.1,a.2) (d.1,b.2) := by
  constructor
  · rintro ⟨P,Q,rfl⟩ ⟨a,a'⟩ ⟨b,b'⟩ ⟨c,c'⟩ ⟨d,d'⟩
    simp only [Matrix.kronecker_apply]
    ring
  · intro h
    by_cases e : M = 0
    · exact ⟨0,0,by rw [e,Matrix.zero_kronecker]⟩
    obtain ⟨c,d,hcd⟩ : ∃ c d, M c d ≠ 0 := by
      by_contra! hn
      exact e (Matrix.ext hn)
    let A : Op X := Matrix.of fun x y => M (x,c.2) (y,d.2)
    let B : Op Y := Matrix.of fun x y => M (c.1,x) (d.1,y) / M c d
    refine ⟨A,B,?_⟩
    ext a b
    rw [Matrix.kronecker_apply]
    simp only [A,B,Matrix.of_apply,← mul_div_assoc]
    exact (eq_div_iff hcd).mpr (h a b c d)

theorem sub_neq {a b : ℂ} (h : a ≠ b) : ∀ᶠ k in along, sub k a ≠ sub k b := by
  filter_upwards [sub_ne (sub_ne_zero.mpr h),sub_add a (-b),sub_neg b] with k m e n
  rw [sub_eq_add_neg,e,n,← sub_eq_add_neg] at m
  exact sub_ne_zero.mp m

theorem entry_nonproduct {M : Op (X × Y)} (h : ¬ProductOperator M) :
    ∀ᶠ k in along, ¬ProductOperator (entry k M) := by
  rw [product_minors] at h
  push Not at h
  obtain ⟨a,b,c,d,e⟩ := h
  filter_upwards [sub_neq e,sub_mul (M a b) (M c d),
    sub_mul (M (a.1,c.2) (b.1,d.2)) (M (c.1,a.2) (d.1,b.2))] with k u v w
  rw [v,w] at u
  exact fun t => u ((product_minors _).mp t a b c d)

variable [Fintype X] [DecidableEq X]
theorem entry_gram {M : Op (X × X)} (h : GramObstruction M) :
    ∀ᶠ k in along, GramObstruction (entry k M) := by
  filter_upwards [entry_nonproduct h.2.2,entry_mul Mᴴ M,entry_adj M,entry_unit h.2.1]
    with k v m a u
  rw [m,a] at v
  exact ⟨by rw [IsHermitian,← a,h.1.eq],u,v⟩

variable {I : Type} [Fintype I] {F : I → Op X}

theorem entry_resolution (h : Resolution F) :
    ∀ᶠ k in along, Resolution (fun i => entry k (F i)) := by
  have ort (i j : I) : ∀ᶠ k in along, i ≠ j → entry k (F i) * entry k (F j) = 0 := by
    filter_upwards [entry_mul (F i) (F j),entry_zero (I := X) (J := X)] with k hm hz
    exact fun ne => by rw [← hm,h.orth i j ne,hz]
  filter_upwards [eventually_all.mpr (fun i => entry_adj (F i)),
    eventually_all.mpr (fun i => entry_mul (F i) (F i)),
    eventually_all.mpr (fun i => eventually_all.mpr (ort i)),
    eventually_all.mpr (fun i => entry_ne (h.nz i)),entry_sum F,entry_one (I := X)]
    with k ha hi ho hn hs hu
  exact ⟨fun i => by rw [← ha,h.adj],fun i => by rw [← hi,h.idem],ho,hn,by rw [← hs,h.total,hu]⟩

omit [DecidableEq X] in
theorem entry_control (F : I → Op X) :
    ∀ᶠ k in along, entry k (control F F) = control (fun i => entry k (F i))
      (fun i => entry k (F i)) := by
  unfold Register.control
  filter_upwards [entry_sum (fun i => F i ⊗ₖ F i),
    eventually_all.mpr (fun i => entry_pair (F i) (F i))] with k h e
  exact h.trans (Finset.sum_congr rfl fun i _ => e i)

end Holant.Specialization
