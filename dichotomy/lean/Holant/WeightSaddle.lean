import Holant.WeightPerturb

/-!
# Strictly complementary flows and prices

The primal object is a nonzero nonnegative linear functional killing
all price changes. Its support is exactly the zero set of the adjusted
cost, including in degenerate cases with many optimal flows.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι]

def optimal (R : Rows ι) (b : ι → ℚ) := {w ∈ R | w ⬝ᵥ b = 0}
def average (R : Rows ι) (b : ι → ℚ) := ∑ w ∈ optimal R b, w

variable {R : Rows ι} {b : ι → ℚ} {V : Submodule ℚ (ι → ℚ)}

theorem average_mass (hr : ∀ w ∈ R, Mass w) (he : (optimal R b).Nonempty) :
    Mass (average R b) := by
  constructor
  · intro i
    rw [average,sum_apply]
    exact sum_nonneg fun w hw => (hr w (mem_filter.mp hw).1).1 i
  rw [average,sum_dotProduct]
  exact sum_pos (fun w hw => (hr w (mem_filter.mp hw).1).2) he

theorem average_positive (hr : ∀ w ∈ R, Mass w) (i : ι) :
    0 < average R b i ↔ Strict R b i := by
  rw [average,sum_apply]
  constructor
  · intro h
    obtain ⟨w,hw,he⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
    exact ⟨w,(mem_filter.mp hw).1,(mem_filter.mp hw).2,lt_of_le_of_ne
      ((hr _ (mem_filter.mp hw).1).1 i) (Ne.symm he)⟩
  rintro ⟨w,hw,h₀,hp⟩
  exact sum_pos' (fun a ha => (hr a (mem_filter.mp ha).1).1 i)
    ⟨w,mem_filter.mpr ⟨hw,h₀⟩,hp⟩

theorem average_balance (hv : ∀ w ∈ R, ∀ v ∈ V, w ⬝ᵥ v = 0) :
    ∀ v ∈ V, average R b ⬝ᵥ v = 0 := by
  intro v h
  rw [average,sum_dotProduct]
  exact sum_eq_zero fun w hw => hv w (mem_filter.mp hw).1 v h

theorem shift (s : ι → ℚ) (hr : ∀ w ∈ R, Mass w) (he : R.Nonempty) :
    ∃ k : ℚ, Holds R (s - k • (1 : ι → ℚ)) ∧ (optimal R (s - k • (1 : ι → ℚ))).Nonempty := by
  obtain ⟨w,hw,hmin⟩ := exists_min_image R (fun a => (a ⬝ᵥ s) / (a ⬝ᵥ 1)) he
  let k := (w ⬝ᵥ s) / (w ⬝ᵥ 1)
  refine ⟨k,?_,⟨w,mem_filter.mpr ⟨hw,?_⟩⟩⟩
  · intro u hu
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_nonneg]
    exact (le_div_iff₀ (hr u hu).2).mp (hmin u hu)
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_eq_zero]
  exact (div_mul_cancel₀ _ (hr w hw).2.ne').symm

structure Saddle (V : Submodule ℚ (ι → ℚ)) (s t μ : ι → ℚ) (k : ℚ) : Prop where
  price : t ∈ V
  mass : Mass μ
  balance : ∀ v ∈ V, μ ⬝ᵥ v = 0
  slack : ∀ i, k ≤ s i + t i
  active : ∀ i, s i + t i = k ↔ 0 < μ i

theorem saddle (s : ι → ℚ) (noGain : ∀ t ∈ V, ∃ i, t i ≤ 0) :
    ∃ (t μ : ι → ℚ) (k : ℚ), Saddle V s t μ k := by
  obtain ⟨R,hr,hv,hb⟩ := certificate V
  have hne : R.Nonempty := by
    by_contra hn
    obtain ⟨t,ht,h⟩ := hb (fun _ => -1) (fun x hx => (hn ⟨x,hx⟩).elim)
    obtain ⟨i,hi⟩ := noGain t ht
    have k : 0 ≤ -1 + t i := h i
    linarith
  obtain ⟨k,h,ho⟩ := shift s hr hne
  obtain ⟨e,he,h'⟩ := perturb hr h
  obtain ⟨t,ht,hs⟩ := hb _ h'
  obtain ⟨hn,ha⟩ := exact_zeros hr hv ht he hs
  refine ⟨t,_,k,ht,average_mass hr ho,average_balance hv,?_,?_⟩
  · intro i
    have g := hn i
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] at g
    linarith
  intro i
  rw [average_positive hr,← ha i]
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
  constructor <;> intro e <;> linarith

end Holant.Weight
