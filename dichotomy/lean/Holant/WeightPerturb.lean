import Holant.WeightCertificate

/-! Exposing exactly the coordinates outside the optimal support. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι]

theorem small {α : Type} (s : Finset α) (f g : α → ℚ) :
    ∃ e : ℚ, 0 < e ∧ ∀ a ∈ s, 0 < f a → e * g a ≤ f a := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨e,he,h⟩ := ih
    have ha : ∃ d : ℚ, 0 < d ∧ (0 < f a → 0 < g a → d * g a ≤ f a) := by
      by_cases hc : 0 < f a ∧ 0 < g a
      · exact ⟨f a / g a,div_pos hc.1 hc.2,fun _ _ => (div_mul_cancel₀ _ hc.2.ne').le⟩
      exact ⟨1,one_pos,fun x y => (hc ⟨x,y⟩).elim⟩
    obtain ⟨d,hd,hd'⟩ := ha
    refine ⟨min e d,lt_min he hd,fun b hb hf => ?_⟩
    by_cases hg : 0 < g b
    · rcases mem_insert.mp hb with rfl|hs
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hg.le).trans (hd' hf hg)
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hg.le).trans (h b hs hf)
    exact (mul_nonpos_of_nonneg_of_nonpos (lt_min he hd).le (le_of_not_gt hg)).trans hf.le

variable {R : Rows ι} {V : Submodule ℚ (ι → ℚ)}

def Strict (R : Rows ι) (b : ι → ℚ) (i : ι) :=
  ∃ w ∈ R, w ⬝ᵥ b = 0 ∧ 0 < w i

def penalty (R : Rows ι) (b : ι → ℚ) (i : ι) : ℚ := if Strict R b i then 0 else 1

theorem penalty_zero (hr : ∀ w ∈ R, Mass w) {b w : ι → ℚ}
    (hw : w ∈ R) (e : w ⬝ᵥ b = 0) : w ⬝ᵥ penalty R b = 0 := by
  apply sum_eq_zero
  intro i _
  rcases ((hr _ hw).1 i).eq_or_lt with h|h
  · rw [← h,zero_mul]
  have hr' : Strict R b i := ⟨w,hw,e,h⟩
  simp [penalty,hr']

theorem perturb (hr : ∀ w ∈ R, Mass w) {b : ι → ℚ} (h : Holds R b) :
    ∃ e : ℚ, 0 < e ∧ Holds R (b - e • penalty R b) := by
  obtain ⟨e,he,hs⟩ := small R (fun w => w ⬝ᵥ b) (fun w => w ⬝ᵥ penalty R b)
  refine ⟨e,he,fun w hw => ?_⟩
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_nonneg]
  rcases (h w hw).eq_or_lt with hz|hp
  · rw [penalty_zero hr hw hz.symm,mul_zero,hz]
  exact hs w hw hp

theorem exact_zeros (hr : ∀ w ∈ R, Mass w)
    (hv : ∀ w ∈ R, ∀ v ∈ V, w ⬝ᵥ v = 0)
    {b t : ι → ℚ} {e : ℚ} (ht : t ∈ V) (he : 0 < e)
    (h : ∀ i, 0 ≤ (b - e • penalty R b) i + t i) :
    (∀ i, 0 ≤ b i + t i) ∧ (∀ i, b i + t i = 0 ↔ Strict R b i) := by
  have lo (i) : e * penalty R b i ≤ b i + t i := by
    have hi := h i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hi
    linarith
  have nn (i) : 0 ≤ b i + t i := by
    apply le_trans _ (lo i)
    rw [penalty]
    split <;> simp [he.le]
  refine ⟨nn,fun i => ⟨fun h0 => ?_,?_⟩⟩
  · by_contra hn
    have hi := lo i
    simp only [penalty,hn,ite_false,mul_one,h0] at hi
    exact he.not_ge hi
  rintro ⟨w,hw,hx,hp⟩
  have eq : w ⬝ᵥ (b + t) = 0 := by rw [dotProduct_add,hx,hv _ hw _ ht,add_zero]
  have hk (j) (_ : j ∈ (univ : Finset ι)) : 0 ≤ w j * (b + t) j :=
    mul_nonneg ((hr w hw).1 j) (nn j)
  exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hk).mp eq i (mem_univ _))).resolve_left hp.ne'

end Holant.Weight
