import Holant.TorusView

/-! One missing label is determined by the other labels on the support. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Gauge Mixing Matrix Finset Bundle
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {K : I → Type} [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
    {R : ∀ i, Set (Op (K i))} {g : Config K → ℂ}


namespace Choice.Frames
open Holant.Pauli.Change.Torus
variable {L : Choice R g} {Q : ∀ i, Rot (K i)} (H : L.Frames Q)
include H

theorem stabilizes (i : I) (hj : ∃ j, j ≠ i) (z : K i → ℝ) (hz : z ∈ toral (R i) (Q i)) :
    ∃ y : ∀ j, K j → ℝ, (∀ j, y j ∈ toral (R j) (Q j)) ∧ y i = z ∧
      ∀ x, turn Q g x ≠ 0 → (∑ j, y j (x j)) = 0 := by
  obtain ⟨y,hy,hi,he⟩ := H.extend i hj z hz
  refine ⟨y,hy,hi,fun x hx => ?_⟩
  have hr := congrArg (fun f => turn Q f x) he
  simp only [map_sum,Finset.sum_apply,slot_amplitude,map_zero,Pi.zero_apply,
    ← Finset.sum_mul,← Complex.ofReal_sum] at hr
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hr).resolve_right hx)

theorem determined (i : I) (hj : ∃ j, j ≠ i) (z : K i → ℝ) (hz : z ∈ toral (R i) (Q i))
    (x x' : Config K) (hx : turn Q g x ≠ 0) (hx' : turn Q g x' ≠ 0)
    (he : ∀ j, j ≠ i → x j = x' j) : z (x i) = z (x' i) := by
  obtain ⟨y,_,hy,h⟩ := H.stabilizes i hj z hz
  have hs := (h x hx).trans (h x' hx').symm
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => y j (x' j)) (mem_univ i),
    hy] at hs
  have hu : (∑ j ∈ univ.erase i, y j (x j)) = ∑ j ∈ univ.erase i, y j (x' j) :=
    sum_congr rfl fun j h' => congrArg (y j) (he j (mem_erase.mp h').1)
  exact add_right_cancel (hs.trans (congrArg (_ + ·) hu.symm))

end Choice.Frames
end Holant.Pauli.Change
