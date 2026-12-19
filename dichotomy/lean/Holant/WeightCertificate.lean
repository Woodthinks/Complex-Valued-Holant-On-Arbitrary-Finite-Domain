import Holant.WeightEliminate
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! A finite homogeneous certificate for all rational costs on one support. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι]

def Mass (w : ι → ℚ) := (∀ i, 0 ≤ w i) ∧ 0 < w ⬝ᵥ 1

theorem eliminate_mass {A : Rows ι} {z : ι → ℚ} (h : ∀ w ∈ A, Mass w) :
    ∀ w ∈ eliminate A z, Mass w := by
  intro w hw
  rcases cases_row hw with ha|⟨u,hu,v,hv,hp,hn,rfl⟩
  · exact h _ ha.1
  obtain ⟨h1,h2⟩ := h u hu
  obtain ⟨h3,h4⟩ := h v hv
  constructor
  · intro i
    dsimp only [cross,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact add_nonneg (mul_nonneg (neg_nonneg.mpr hn.le) (h1 i)) (mul_nonneg hp.le (h3 i))
  rw [cross_dot]
  exact add_pos (mul_pos (neg_pos.mpr hn) h2) (mul_pos hp h4)

theorem eliminate_annihilate {A : Rows ι} {z v : ι → ℚ} (h : ∀ w ∈ A, w ⬝ᵥ v = 0) :
    ∀ w ∈ eliminate A z, w ⬝ᵥ v = 0 := by
  intro w hw
  rcases cases_row hw with ha|⟨u,hu,t,ht,_,_,rfl⟩
  · exact h _ ha.1
  rw [cross_dot,h u hu,h t ht,mul_zero,mul_zero,add_zero]

theorem rows (V : Submodule ℚ (ι → ℚ)) (s : Finset (ι → ℚ))
    (hs : ∀ z ∈ s, z ∈ V) (A : Rows ι) (ha : ∀ w ∈ A, Mass w) :
    ∃ R : Rows ι, (∀ w ∈ R, Mass w) ∧
      (∀ v, (v ∈ s ∨ (∀ a ∈ A, a ⬝ᵥ v = 0)) → ∀ w ∈ R, w ⬝ᵥ v = 0) ∧
      (∀ b, Holds R b → ∃ t ∈ V, Holds A (b + t)) := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    refine ⟨A,ha,fun v h => h.resolve_left (notMem_empty v),fun b hb => ?_⟩
    exact ⟨0,V.zero_mem,by rwa [add_zero]⟩
  | @insert z s hz ih =>
    obtain ⟨R,hR,hv,hb⟩ := ih (fun _ h => hs _ (mem_insert_of_mem h))
      (eliminate A z) (eliminate_mass ha)
    refine ⟨R,hR,?_,?_⟩
    · intro v h
      apply hv
      rcases h with he|he
      · rcases mem_insert.mp he with rfl|h'
        · exact Or.inr (fun _ h => eliminate_zero h)
        exact Or.inl h'
      exact Or.inr (eliminate_annihilate he)
    intro b h
    obtain ⟨t,ht,h0⟩ := hb b h
    obtain ⟨q,hq⟩ := price_exists h0
    exact ⟨t + q • z,V.add_mem ht (V.smul_mem q (hs z (mem_insert_self _ _))),
      by rwa [← add_assoc]⟩

theorem certificate (V : Submodule ℚ (ι → ℚ)) :
    ∃ R : Rows ι, (∀ w ∈ R, Mass w) ∧
      (∀ w ∈ R, ∀ v ∈ V, w ⬝ᵥ v = 0) ∧
      (∀ b, Holds R b → ∃ t ∈ V, ∀ i, 0 ≤ b i + t i) := by
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian V
  let A := univ.image (fun i : ι => Pi.single i (1 : ℚ))
  have ha : ∀ w ∈ A, Mass w := by
    intro w h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    refine ⟨fun k => ?_,by rw [single_one_dotProduct,Pi.one_apply]; exact one_pos⟩
    rw [Pi.single_apply]
    split <;> norm_num
  have hm (v) (hv : v ∈ s) : v ∈ V := by rw [← hs]; exact Submodule.subset_span hv
  obtain ⟨R,hr,hv,hb⟩ := rows V s hm A ha
  refine ⟨R,hr,?_,?_⟩
  · intro w hw v h
    rw [← hs] at h
    induction h using Submodule.span_induction with
    | mem a ha => exact hv a (.inl ha) w hw
    | zero => exact dotProduct_zero _
    | add x y _ _ hx hy => rw [dotProduct_add,hx,hy,zero_add]
    | smul r x _ hx => rw [dotProduct_smul,hx,smul_zero]
  intro b h
  obtain ⟨t,ht,ht'⟩ := hb b h
  refine ⟨t,ht,fun i => ?_⟩
  simpa only [single_one_dotProduct,Pi.add_apply] using ht' _ (mem_image.mpr
    ⟨i,mem_univ i,rfl⟩)

end Holant.Weight
