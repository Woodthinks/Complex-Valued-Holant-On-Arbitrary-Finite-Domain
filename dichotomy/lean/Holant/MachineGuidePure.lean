import Holant.MachineGuideEnumerate
import Holant.MachineTransitionPrimal

/-! At a nontrivial axis the reset and the pure visit have different
transfer matrices. Comparing with the reset therefore reads exactly
the continuation needed for a guide. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Holant.Oracle.Transfer
open Matrix ClassicalSum.Cycle
open scoped Classical

variable {A K : Type} [Field K] [Fintype A]
  {P Q M N : Matrix A A K} {T : MapOn A K} {p : Prop}

private theorem pure_rank (hp : Transition.Support P) (h : Transition.Pure P Q M N) :
    P.rank ≤ (Transition.C M N).rank := by
  obtain ⟨a,b,hab⟩ : ∃ a b,P a b ≠ 0 := by
    by_contra! he
    exact hp.unit (by rw [show P = 0 from Matrix.ext he,Matrix.trace_zero])
  have hs : (Transition.C P P).submatrix (fun i => (i,b)) (fun j => (j,a)) =
      (P a b) • P := Matrix.ext fun _ _ => mul_comm _ _
  have ht := Matrix.rank_submatrix_le (Transition.C P P) (fun i => (i,b)) (fun j => (j,a))
  rw [hs,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hab)] at ht
  have hprod := Matrix.rank_mul_le_left (Transition.C M N) (Transition.C N M)
  rw [Transition.C_mul_C,h.right] at hprod
  exact ht.trans hprod

private theorem reset_rank (P Q : Matrix A A K) : (Transition.Z P Q).rank ≤ 1 := by
  have h : Transition.Z P Q = vecMulVec (fun i : A × A => P i.1 i.2)
      (fun j : A × A => Q j.2 j.1 * Q.trace⁻¹) := Matrix.ext fun _ _ => mul_assoc _ _ _
  rw [h]
  exact Matrix.rank_vecMulVec_le _ _

theorem nonreset_iff (h : Transition.Step P Q M T p) (hd : 1 < P.rank) :
    T ≠ Transition.Z P Q ↔ p := by
  refine ⟨fun hne => not_not.mp fun hp => hne (h.product hp),fun hp he => ?_⟩
  obtain ⟨N,hn,ht⟩ := h.pure hp
  have hbound := pure_rank h.start hn
  rw [← ht,he] at hbound
  exact (not_le_of_gt hd) (hbound.trans (reset_rank P Q))

theorem step_of_projective_primal {F : Matrix A A K} (h : Transition.Step P Q F T p)
    (scale : p → ∃ c : K,c ≠ 0 ∧ F = c • M) : Transition.Step P Q M T p := by
  refine ⟨h.start,h.finish,?_,h.product⟩
  intro hp
  obtain ⟨c,hc,hF⟩ := scale hp
  obtain ⟨N,hN,hT⟩ := h.pure hp
  have hscale := pure_scale hN (inv_ne_zero hc)
  rw [hF,smul_smul,inv_mul_cancel₀ hc,one_smul,inv_inv] at hscale
  refine ⟨c • N,hscale,?_⟩
  rw [hT,← conjugation_scale F N (inv_ne_zero hc),hF,smul_smul,inv_mul_cancel₀ hc,one_smul,inv_inv]

variable {X : Type} {enc : X → Word} {F : X → Type} [∀ x,Field (F x)] {e : Index F}
  {d : ℕ} [NeZero d]
  {P₀ Q₀ : ∀ x,Matrix (Fin d) (Fin d) (F x)} {T₀ : ∀ x,Box d (F x)}

theorem nonreset_test (g : e.RingOps false (fun _ => True) enc)
    (hP : Chart.MatRead enc e P₀) (hQ : Chart.MatRead enc e Q₀) (hT : Boxes enc e T₀) :
    Tests enc (fun x => T₀ x ≠ Transition.Z (P₀ x) (Q₀ x)) :=
  (hT.eq (box_tape (product_box_read g hP hQ)) (fun x => box_inj (e.scalar_unique x))).not

end Holant.Oracle.Transfer
