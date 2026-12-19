import Holant.ClassicalConditionalGate

/-!
# Simultaneous spectral powers on a partial register

The equality of powered controls applies to singular inputs and to
registers whose visible projections sum to a proper support.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Conditional

open Register

variable {A X I : Type} [Fintype I] [Fintype A] [Fintype X]
  {E : I → Op A} {M : I → Op X}

theorem Sectors.positive_control (h : Sectors E) (hm : ∀ i, (M i).PosSemidef) :
    (Register.control E M).PosSemidef := by
  classical
  apply Matrix.nonneg_iff_posSemidef.mp
  exact Finset.sum_nonneg fun i _ => ((h.positive i).kronecker (hm i)).nonneg

theorem Sectors.block (h : Sectors E) (M : I → Op X) (i : I) (D : Op X) :
    Register.control E M * (E i ⊗ₖ D) = E i ⊗ₖ (M i * D) := by
  rw [Register.control,Matrix.sum_mul,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [← Matrix.mul_kronecker_mul,h.idem]
  intro j _ hji
  rw [← Matrix.mul_kronecker_mul,h.orth _ _ hji,Matrix.zero_kronecker]

variable [DecidableEq A] [DecidableEq X]

theorem Sectors.power (h : Sectors E) (hm : ∀ i, (M i).PosSemidef) (t : ℝ) :
    powerAt (h.positive_control hm) t = Register.control E (fun i => powerAt (hm i) t) := by
  let H := h.positive_control hm
  have he : Register.control E M * Register.control E (fun _ => (1 : Op X)) = Register.control E M := by
    simp only [h.mul,Matrix.mul_one]
  have hr : powerAt H t * Register.control E (fun _ => (1 : Op X)) = powerAt H t := by
    have hx : powerAt H t = powerAt H (t-1) * Register.control E M := by
      calc
        _ = powerAt H (t-1) * powerAt H 1 := by rw [powerAt_mul,sub_add_cancel]
        _ = _ := by rw [powerAt_one]
    rw [hx,Matrix.mul_assoc,he]
  rw [← hr]
  change powerAt H t * (∑ i, E i ⊗ₖ (1 : Op X)) = ∑ i, E i ⊗ₖ powerAt (hm i) t
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu : Register.control E M * (E i ⊗ₖ (1 : Op X)) = E i ⊗ₖ ((1 : ℂ) • M i) := by
    rw [h.block,Matrix.mul_one,one_smul]
  rw [functional H (hm i) 1 hu t,map_one,one_smul]

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  {P : Placement C D A} {Q : Placement C D X}

theorem powered (H : Physical S) (h : Sectors E) (hm : ∀ i, (M i).PosSemidef)
    (hg : (P.pair Q).Allows S (Register.control E M)) (t : ℝ) :
    (P.pair Q).Allows S (Register.control E (fun i => powerAt (hm i) t)) := by
  rw [← h.power]
  exact H.supported_power _ hg t

theorem selected (H : Physical S) (h : Sectors E)
    (hc : (P.pair P).Allows S (Register.control E E))
    {Y : Type} [Fintype Y] [DecidableEq Y] {T : Placement C D Y}
    {R : I → Op (X × Y)} (hg : (P.pair (Q.pair T)).Allows S (Register.control E R)) (i : I) :
    Reader.Pass (R i) := by
  intro hp hn
  have hsq := hg.mul (hg.adjoint H.adjoint)
  rw [control_adj _ _ h.adj,h.mul] at hsq
  have hk (j : I) : (R j * (R j)ᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _
  have hr := powered H h hk hsq (1/2)
  have hx := positive H h hc hr (fun j => powerAt_pos _ _) i
  have ht : powerAt (hk i) (1/2) = R i := by
    rw [powerAt_root]
    exact (CFC.sqrt_eq_iff _ _ (hk i).nonneg hp.nonneg).mpr (by rw [hp.isHermitian.eq])
  rw [ht] at hx
  exact hx hp hn

end Conditional

end Holant.Pauli

