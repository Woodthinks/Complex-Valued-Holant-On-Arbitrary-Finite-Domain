import Holant.MachineScanLabels
import Holant.MachineScanExchange

/-! Sector numbers are implicit in the copy tensor. A change of
sector count cannot be lost under specialization. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace Holant.Oracle.Chart.Transfer
open Channel Pauli Conditional Descent Channel.Filtration.ReplayOp
open scoped Kronecker Classical

variable {X I J K : Type} [Fintype X] [Fintype I] [Fintype J] [DecidableEq X] [Field K]
  {v : Place K} {E : I → Channel.Op X} {H : J → Channel.Op X}
  {C D : Matrix (X × X) (X × X) K}

theorem copy_specialize {p : ℕ} [CharP K p] (hp : Fintype.card X < p)
    (h : Sectors E) (a : Along v (Register.control E E) C) :
    ∃ U : I → Matrix X X K, Cut U ∧ (∀ i, Along v (E i) (U i)) ∧ Cut.copy U = C := by
  obtain ⟨M,f,rfl⟩ := a
  let V : View K X := ⟨1,fun _ => 0⟩
  have z : At v (V.pair V) (equal E) :=
    ⟨_,f,stable.mpr (fun _ _ _ => le_rfl)⟩
  choose U u _ using At.blocks h.idem h.orth z
  have l : (fun i => v.A.subtype.mapMatrix (U i)) = E := funext u
  have hd := Images.reduce_cut v.A.subtype v.reduce Subtype.val_injective hp (l.symm ▸ h)
  have r : equal U = M := by
    apply into_generic v
    rw [map_equal,l]
    exact f.symm
  refine ⟨_,hd,fun i => ⟨_,u i,rfl⟩,?_⟩
  rw [← r]
  exact (map_equal v.reduce U).symm

theorem number_changed {p : ℕ} [CharP K p] (hp : Fintype.card X < p)
    (h : Sectors E) (a : Along v (Register.control E E) C)
    (t : Sectors H) (b : Along v (Register.control H H) D)
    (z : Fintype.card I ≠ Fintype.card J) : C ≠ D := by
  obtain ⟨U,m,_,rfl⟩ := copy_specialize hp h a
  obtain ⟨V,n,_,rfl⟩ := copy_specialize hp t b
  intro e
  obtain ⟨σ,_⟩ := Cut.unique m n e
  exact z (Fintype.card_congr σ)

omit [DecidableEq X] [Fintype X] in
theorem same_copy (a : Along v (Register.control E E) C) (b : Along v (Register.control H H) D)
    (σ : I ≃ J) (e : ∀ i, E i = H (σ i)) : C = D := by
  have h : Register.control E E = Register.control H H := by
    simp only [Register.control,e]
    exact Equiv.sum_comp σ (fun j => H j ⊗ₖ H j)
  rw [h] at a
  exact Images.same_value a b

omit [DecidableEq X] in
theorem complete_register (h : Sectors E) (k : Sectors H)
    (e : ∑ i, E i = ∑ j, H j) (a : ∀ i, ∃ j, E i = H j) :
    ∃ σ : I ≃ J, ∀ i, E i = H (σ i) := by
  choose f g using a
  have l : Cut E := ⟨h.idem,h.orth,h.live⟩
  have s : Function.Bijective f := by
    refine ⟨fun i j u => l.injective ((g i).trans ((congrArg H u).trans (g j).symm)),?_⟩
    intro j
    by_contra! z
    have t := congrArg (H j * ·) e
    rw [Matrix.mul_sum,Matrix.mul_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ _),
      k.idem] at t
    · exact k.live j (t.symm.trans (Finset.sum_eq_zero fun i _ => by
        rw [g,k.orth j (f i) (z i).symm]))
    exact fun i _ hi => k.orth j i hi.symm
  exact ⟨Equiv.ofBijective f s,g⟩

end Holant.Oracle.Chart.Transfer
