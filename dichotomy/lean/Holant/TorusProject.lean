import Holant.TorusFixed
import Holant.TorusDensity

/-! Projection of a diagonal direction is diagonal in every admissible tilt. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Gauge Mixing Matrix Finset Bundle
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {K : I → Type} [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
    {R : ∀ i, Set (Op (K i))} {g : Config K → ℂ}


namespace Torus

theorem project_central (Y : ∀ i, Op (K i)) (h : ∀ j, (Y j).IsHermitian)
    (f : Config K → ℂ) (hy : total Y f = 0) {i j : I} (hne : i ≠ j)
    (hf : (reduced f (one K i)).PosDef)
    (N : Op (K j)) (hc : Commute (Y j) N) :
    Commute (Y i) (project f i j hne N) := by
  let A := one K i
  let B := one K j
  let D := project f i j hne N
  let Z := Y i * D - D * Y i
  have hz : total Y (slot A D f) = slot A Z f := total_slot _ _ _ _ hy
  have hn : total Y (slot B N f) = 0 := by
    rw [total_slot _ _ j _ hy,hc.eq,slot_sub,sub_self]
  have eq : star (slot A Z f) ⬝ᵥ slot A Z f = 0 := by
    nth_rw 2 [← hz]
    rw [← total_symm _ _ _ h,total_slot _ _ _ _ hy,← project_dot _ hne hf _ N,← total_slot _ _ _ _ hy,
      total_symm _ _ _ h,hn,dotProduct_zero]
  have ez := dotProduct_star_self_eq_zero.mp eq
  apply (slot_faithful A f).mp hf
  exact sub_eq_zero.mp ((slot_sub A f (Y i * D) (D * Y i)).symm.trans ez)

end Torus

namespace Choice.Frames
open Holant.Pauli.Change.Torus
variable {L : Choice R g} {Q : ∀ i, Rot (K i)} (H : L.Frames Q)
include H

theorem project_mem {f : Config K → ℂ}
    (hs : ∀ x, turn Q f x ≠ 0 → turn Q g x ≠ 0)
    {i j : I} (hne : i ≠ j) (hf : (reduced f (one K i)).PosDef)
    (N : Op (K j)) (hn : N ∈ L.torus j) (ht : project f i j hne N ∈ Space R f i) :
    project f i j hne N ∈ L.torus i := by
  apply L.maximal i ht.1 ht.2.1
  intro M hm
  obtain ⟨z,hz,rfl⟩ := (H i).expand hm
  obtain ⟨y,hy,hi,he⟩ := H.stabilizes i ⟨j,hne.symm⟩ z hz
  let Y k := realRotate (Q k) (y k)
  have hY : total Y f = 0 := by
    have hh : turn Q (total Y f) = 0 := by
      ext x
      simp only [total,Y,map_sum,Finset.sum_apply,slot_amplitude,← Finset.sum_mul,
        ← Complex.ofReal_sum,Pi.zero_apply]
      by_cases hx : turn Q f x = 0
      · rw [hx,mul_zero]
      rw [he x (hs _ hx),Complex.ofReal_zero,zero_mul]
    rw [← back Q (total Y f),hh,Matrix.mulVec_zero]
  rw [← hi]
  exact (project_central Y (fun _ => realRotate_hermitian _ _) f hY hne hf N
    (L.commute j (((H j).iff _).mpr (hy j)) hn)).symm

end Choice.Frames
end Holant.Pauli.Change
