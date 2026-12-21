import Framework.Order
import Framework.Selection

/-! Opposite exposed faces of the nonzero spectrum. The height is a
rational functional on the divisible hull. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Holant.Framework.Face
open Module Matrix Spectral

def Exposed (s : Finset ℂ) (H : Set ℂ) : Prop :=
  ∀ r, ∃ G : Set ℂ, ∀ j : Fin r → s, (∏ i, (j i).val) ∈ G ↔ ∀ i, (j i).val ∈ H

theorem log_product {I : Type} (s : Finset I) (x : I → ℂ) (hx : ∀ i, x i ≠ 0) :
    logClass (∏ i ∈ s, x i) = ∑ i ∈ s, logClass (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e := log_mul (one_ne_zero : (1:ℂ) ≠ 0) one_ne_zero
    simp only [one_mul] at e
    rw [Finset.prod_empty,Finset.sum_empty]
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,
      log_mul (hx i) (Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)),ih]

theorem exposed (s : Finset ℂ) (nz : ∀ x ∈ s, x ≠ 0)
    (φ : Dual ℚ Spectral.V) (b : ℚ) (ub : ∀ x ∈ s, φ (logClass x) ≤ b) :
    Exposed s {x | φ (logClass x) = b} := by
  intro r
  refine ⟨{x | φ (logClass x) = ∑ _ : Fin r, b},fun j => ?_⟩
  simp only [Set.mem_ofPred_eq,log_product _ _ (fun i => nz _ (j i).property),map_sum]
  rw [Finset.sum_eq_sum_iff_of_le (fun i _ => ub _ (j i).property)]
  simp

variable {D : Type} [Fintype D] [DecidableEq D] {T : Matrix D D ℂ}

theorem opposite (h : ¬ Periodic T) :
    let s := Difference.modes T.toLin'
    ∃ H G : Set ℂ, Exposed s H ∧ Exposed s G ∧ Disjoint H G ∧
      (∃ u ∈ s, u ∈ H) ∧ (∃ u ∈ s, u ∈ G) := by
  classical
  let s := Difference.modes T.toLin'
  have nz (x : ℂ) (hx : x ∈ s) := ((Difference.mem_modes _).mp hx).2
  unfold Periodic at h
  push Not at h
  obtain ⟨x,hx,y,hy,nx,ny,bad⟩ := h
  have xs : x ∈ s := (Difference.mem_modes _).mpr ⟨Projective.root.mp hx,nx⟩
  have ys : y ∈ s := (Difference.mem_modes _).mpr ⟨Projective.root.mp hy,ny⟩
  have ne : logClass x ≠ logClass y := by
    intro ex
    obtain ⟨k,hk,eq⟩ := torsion_of_equal nx ny ex
    exact bad k hk eq
  let _ : Module.Free ℚ Spectral.V := Module.Free.of_basis (Module.Basis.ofVectorSpace ℚ Spectral.V)
  obtain ⟨φ,e⟩ := Module.Projective.exists_dual_ne_zero ℚ (sub_ne_zero.mpr ne)
  rw [map_sub,sub_ne_zero] at e
  obtain ⟨a,ha,max⟩ := Finset.exists_max_image s (φ ∘ logClass) ⟨x,xs⟩
  obtain ⟨b,hb,min⟩ := Finset.exists_min_image s (φ ∘ logClass) ⟨x,xs⟩
  refine ⟨_,_,exposed s nz φ (φ (logClass a)) max,
    exposed s nz (-φ) (-φ (logClass b)) (fun t ht => neg_le_neg (min t ht)),
    ?_,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩
  apply Set.disjoint_left.mpr
  intro v hv kv
  change φ (logClass v) = φ (logClass a) at hv
  change -φ (logClass v) = -φ (logClass b) at kv
  have cmp := hv.symm.trans (neg_inj.mp kv)
  apply e
  exact le_antisymm ((max x xs).trans (cmp.le.trans (min y ys)))
    ((max y ys).trans (cmp.le.trans (min x xs)))

end Holant.Framework.Face
