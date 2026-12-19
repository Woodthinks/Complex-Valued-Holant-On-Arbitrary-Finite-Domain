import Holant.ScalarStress

/-! Balance of a product in which all opposite conditional marginals
are proportional to the same pair of transposed projectors. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Many
open Matrix Function Pauli Pauli.Change Select Finset
open scoped Classical
variable {C D W : Type} {I : W → Type} [Fintype C] [DecidableEq C]
    [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
    [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]

namespace Local
variable (pin : (Σ v,I v) ≃ C × Bool) (f : ∀ v, (I v → D) → ℂ)

omit [DecidableEq W] [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D] in
theorem tensor_live (hf : ∀ v, f v ≠ 0) : tensor pin f ≠ 0 := by
  choose a ha using fun v => Function.ne_iff.mp (hf v)
  intro hz
  have h := unpack_tensor pin f a
  rw [hz] at h
  exact (prod_ne_zero_iff.mpr (fun v _ => ha v)) h.symm

omit [DecidableEq W] [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D] in
theorem flat_tensor (x : C × Bool → D) :
    flat (tensor pin f) x = ∏ v, f v (fun i => x (vpin pin v i)) := by
  refine prod_congr rfl fun v _ => congrArg (f v) (funext fun i => ?_)
  exact congrFun (separate.apply_symm_apply x) (pin ⟨v,i⟩)

theorem tensor_density (hf : ∀ v,f v ≠ 0) (p : Σ v,I v) :
    ∃ c : ℂ, c ≠ 0 ∧ Select.rho (flat (tensor pin f)) (pin p) =
      c • marginal I (fun _ => D) f p := by
  let g := flat (tensor pin f)
  have h : ∃ c : ℂ, c ≠ 0 ∧ reduced g (Select.block (vpin pin p.1)) =
      c • vecMulVec (f p.1) (star (f p.1)) := by
    apply Select.pure _ _ _ (fun x => ∏ u ∈ univ.erase p.1, f u (fun i => x (vpin pin u i)))
      (flat_ne (tensor_live pin f hf))
    · intro a
      rw [flat_tensor,← mul_prod_erase _ _ (mem_univ p.1)]
      rfl
    intro a b e
    refine prod_congr rfl fun u hu => congrArg (f u) (funext fun i => e _ ?_)
    rintro hi
    obtain ⟨j,_,h⟩ := mem_map.mp hi
    exact (mem_erase.mp hu).1 (Sigma.mk.inj (pin.injective h)).1.symm
  obtain ⟨c,hc,he⟩ := h
  exact ⟨c,hc,Select.rho_of_block (vpin pin p.1) he p.2⟩

theorem tensor_balanced (hf : ∀ v,f v ≠ 0)
    (h : ∀ a, ∃ c : ℂ, (marginal I (fun _ => D) f (pin.symm (a,true)))ᵀ =
      c • marginal I (fun _ => D) f (pin.symm (a,false))) :
    Balanced (tensor pin f) := by
  apply balance_by_rays (tensor_live pin f hf)
  intro a
  obtain ⟨c,he⟩ := h a
  obtain ⟨x,hx,l⟩ := tensor_density pin f hf (pin.symm (a,false))
  obtain ⟨y,_,r⟩ := tensor_density pin f hf (pin.symm (a,true))
  rw [Equiv.apply_symm_apply] at l r
  refine ⟨y*c/x,?_⟩
  rw [l,r,Matrix.transpose_smul,he,smul_smul,smul_smul,div_mul_cancel₀ _ hx]

end Local
end Holant.Many
