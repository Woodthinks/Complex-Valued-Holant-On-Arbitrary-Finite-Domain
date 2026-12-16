import Holant.RankSupported
import Mathlib.FieldTheory.PrimitiveElement

/-! A single number field for an unbounded source of returns with finitely
many additional algebraic constants. A new gate may be used arbitrarily
often after its first interpolation. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Rank
open Holant.Interpolation Matrix
variable {D : Type}

abbrev Alg (A : Mat D) := ∀ i j, IsAlgebraic ℚ (A i j)
abbrev Within (K : IntermediateField ℚ ℂ) (A : Mat D) := ∀ i j, A i j ∈ K

variable {K L : IntermediateField ℚ ℂ} {S : Set (Mat D)} {U V : Mat D}

def Common (S : Set (Mat D)) : Prop :=
  ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ ∀ M ∈ S, Within K M

theorem over (h : ∀ M ∈ S, Within K M) : Over K S := by
  intro M hm
  exact ⟨Matrix.of fun i j => (⟨M i j,h M hm i j⟩ : K),rfl⟩

theorem within_over (h : Over K S) : ∀ M ∈ S, Within K M := by
  intro M hm
  obtain ⟨U,rfl⟩ := h _ hm
  exact fun i j => (U i j).property

theorem Common.mono (h : Common S) {T : Set (Mat D)} (he : T ⊆ S) : Common T := by
  obtain ⟨K,_,hs⟩ := h
  exact ⟨K,by assumption,fun A ha => hs A (he ha)⟩

theorem Common.alg (h : Common S) (M : Mat D) (hm : M ∈ S) : Alg M := by
  obtain ⟨K,hK,hs⟩ := h
  intro i j
  let x : K := ⟨_,hs M hm i j⟩
  exact IsAlgebraic.algHom K.val (Algebra.IsAlgebraic.isAlgebraic x)

variable [Fintype D]

theorem Common.insert (h : Common S) (hu : Alg U) : Common (insert U S) := by
  obtain ⟨K,hK,hs⟩ := h
  let J := Set.range (tab U)
  let L := IntermediateField.adjoin ℚ J
  let : Finite J := (Set.finite_range (tab U)).to_subtype
  let : FiniteDimensional ℚ L := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact (hu i j).isIntegral
  refine ⟨K ⊔ L,IntermediateField.finiteDimensional_sup _ _,?_⟩
  rintro M (rfl|hM) i j
  · exact (le_sup_right : L ≤ K ⊔ L) (IntermediateField.subset_adjoin ℚ J ⟨(i,j),rfl⟩)
  · exact (le_sup_left : K ≤ K ⊔ L) (hs M hM i j)

theorem within_mul (h : Within K U) (g : Within K V) : Within K (U * V) := by
  intro i j
  rw [Matrix.mul_apply]
  exact K.sum_mem (fun k _ => K.mul_mem (h i k) (g k j))

variable [DecidableEq D]

omit [Fintype D] in
theorem within_one (K : IntermediateField ℚ ℂ) : Within K (1 : Mat D) := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact K.one_mem
  · exact K.zero_mem

theorem Common.monoid (h : Common S) : Common (Submonoid.closure S : Set (Mat D)) := by
  obtain ⟨K,hK,hs⟩ := h
  refine ⟨K,hK,?_⟩
  intro M hm
  change M ∈ Submonoid.closure S at hm
  induction hm using Submonoid.closure_induction with
  | mem a ha => exact hs a ha
  | one => exact within_one K
  | mul a b _ _ ha hb => exact within_mul ha hb

theorem within_retract (hu : Within K U) : ∃ G : Mat D, U * G * U = U ∧ Within K G := by
  let B : Matrix D D K := Matrix.of fun i j => ⟨_,hu i j⟩
  obtain ⟨C,hC⟩ := retract_matrix B
  exact ⟨(algebraMap K ℂ).mapMatrix C,by
    change (algebraMap K ℂ).mapMatrix B * _ * (algebraMap K ℂ).mapMatrix B = _
    rw [← map_mul,← map_mul,hC]; rfl,fun i j => (C i j).property⟩

theorem within_inverse (hu : Within K U) (ht : IsUnit U) : Within K U⁻¹ := by
  obtain ⟨G,hg,h⟩ := within_retract hu
  have he : G = U⁻¹ := by
    apply ht.mul_left_cancel
    rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ht)]
    apply ht.mul_right_cancel
    rw [hg,one_mul]
  rwa [← he]

theorem within_corner (hp : Within K U) (hv : Within K V) : Within K (corner U V) := by
  intro i j
  simp only [corner,Matrix.add_apply,Matrix.sub_apply]
  exact K.add_mem (within_mul (within_mul hp hv) hp i j)
    (K.sub_mem (within_one K i j) (hp i j))

end Holant.Rank
