import Holant.TorusMarginal

/-! Conditional expectations of torus observables act on the source
as well as the target of a projection. -/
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

theorem observables {f : Config K → ℂ} (hf : Spot R f)
    (hs : ∀ x, turn Q f x ≠ 0 → turn Q g x ≠ 0)
    {i j : I} (hne : i ≠ j) (b : K j → ℝ) (hb : b ∈ toral (R j) (Q j)) :
    ∃ a ∈ toral (R i) (Q i), ∃ w ∈ toral (R j) (Q j),
      (∀ x, turn Q f x ≠ 0 → a (x i) = w (x j)) ∧
      (∀ r, Weight.marginal (fun x : Config K => x i) (fun x => mass Q f x * b (x j)) r =
        Weight.marginal (fun x : Config K => x i) (fun x => mass Q f x * a (x i)) r) := by
  let B := realRotate (Q j) b
  have hB : B ∈ L.torus j := ((H j).iff b).mpr hb
  have hC : Commute B (reduced f (one K j)) := by
    obtain ⟨a,_,he⟩ := H.log_density j f hs (hf.full j) (hf.log j)
    rw [← he]
    exact diagonal_commute _ _ _
  have hN : B ∈ Space R f j := ⟨hb,realRotate_hermitian _ _,hC⟩
  obtain ⟨ha,he⟩ := hf.projects i j hne B hN
  have hw := (hf.projects j i hne.symm _ ha).1
  have ha₀ := H.project_mem hs hne (hf.full i) B hB ha
  have hw₀ := H.project_mem hs hne.symm (hf.full j) _ ha₀ hw
  obtain ⟨a,hA,hA'⟩ := (H i).expand ha₀
  obtain ⟨w,hW,hW'⟩ := (H j).expand hw₀
  refine ⟨a,hA,w,hW,?_,marginal_project Q f hne (hf.full i) a b hA'⟩
  rw [← hW',← hA'] at he
  intro x hx
  have hr := congrArg (fun u => turn Q u x) he
  simp only [slot_amplitude] at hr
  exact Complex.ofReal_inj.mp (mul_right_cancel₀ hx hr)

end Choice.Frames
end Holant.Pauli.Change
