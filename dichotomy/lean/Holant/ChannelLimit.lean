import Holant.ChannelSpectrum

/-!
# Powers and rank of the channel

The weighted matrix model admits an orthonormal eigenbasis. Its powers
converge entrywise to the spectral projector at one. Equality of ranks
between any positive power and the limit characterizes idempotence.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]

open Filter Topology

variable [DecidableEq X] [DecidableEq Y] {V : K → Matrix X Y ℂ}

theorem projection_iff_model (h : Supported V) :
    IsProjection V ↔ model h * model h = model h := by
  constructor
  · intro hp
    apply Matrix.ext_of_mulVec_single
    intro i
    obtain ⟨A, ha⟩ := (coordinates h.target).surjective (Pi.single i (1 : ℂ))
    rw [← ha, ← Matrix.mulVec_mulVec, model_mulVec, model_mulVec, hp]
  · intro he A
    apply (coordinates h.target).injective
    rw [← model_mulVec h, ← model_mulVec h, Matrix.mulVec_mulVec, he]

def spectral (h : Supported V) (u : X × X → ℂ) : Op (X × X) :=
  Unitary.conjStarAlgAut ℂ _ (model_hermitian h).eigenvectorUnitary (Matrix.diagonal u)

theorem spectral_mul (h : Supported V) (u v : X × X → ℂ) :
    spectral h u * spectral h v = spectral h (fun i => u i * v i) := by
  unfold spectral
  rw [← map_mul, Matrix.diagonal_mul_diagonal]

theorem spectral_injective (h : Supported V) : Function.Injective (spectral h) := by
  intro u v he
  have hd := (Unitary.conjStarAlgAut ℂ _ (model_hermitian h).eigenvectorUnitary).injective he
  exact Matrix.diagonal_injective hd

theorem model_spectral (h : Supported V) :
    model h = spectral h (fun i => (values h i : ℂ)) :=
  (model_hermitian h).spectral_theorem

theorem model_power (h : Supported V) (m : ℕ) :
    model h ^ m = spectral h (fun i => (values h i : ℂ) ^ m) := by
  rw [model_spectral]
  unfold spectral
  rw [← map_pow, Matrix.diagonal_pow]
  rfl

theorem projection_iff_values (h : Supported V) :
    IsProjection V ↔ ∀ i, values h i = 0 ∨ values h i = 1 := by
  rw [projection_iff_model h, model_spectral, spectral_mul, (spectral_injective h).eq_iff]
  constructor
  · intro he i
    have hs : (values h i : ℂ) * ((values h i : ℂ) - 1) = 0 := by
      rw [mul_sub, mul_one, sub_eq_zero]
      exact congrFun he i
    rcases mul_eq_zero.mp hs with h0 | h1
    · exact Or.inl (Complex.ofReal_eq_zero.mp h0)
    · exact Or.inr (Complex.ofReal_eq_one.mp (sub_eq_zero.mp h1))
  · intro he
    funext i
    rcases he i with hi | hi <;> simp [hi]

theorem interior_of_not_projection (h : Supported V) (hp : ¬IsProjection V) :
    ∃ i, 0 < values h i ∧ values h i < 1 := by
  rw [projection_iff_values h] at hp
  push Not at hp
  obtain ⟨i, h0, h1⟩ := hp
  exact ⟨i, lt_of_le_of_ne (values_nonneg h i) h0.symm, lt_of_le_of_ne (values_le_one h i) h1⟩

def keep (h : Supported V) (i : X × X) : ℂ := if values h i = 1 then 1 else 0

def limitModel (h : Supported V) := spectral h (keep h)

theorem limitModel_idempotent (h : Supported V) :
    limitModel h * limitModel h = limitModel h := by
  rw [limitModel, spectral_mul]
  apply congrArg (spectral h)
  funext i
  simp only [keep]
  split <;> simp

theorem model_limitModel (h : Supported V) : model h * limitModel h = limitModel h := by
  rw [model_spectral, limitModel, spectral_mul]
  apply congrArg (spectral h)
  funext i
  by_cases hi : values h i = 1 <;> simp [keep, hi]

theorem spectral_continuous (h : Supported V) : Continuous (spectral h) := by
  unfold spectral
  simp only [Unitary.conjStarAlgAut_apply]
  exact (continuous_const.matrix_mul continuous_id.matrix_diagonal).matrix_mul continuous_const

theorem model_tendsto (h : Supported V) :
    Tendsto (fun m : ℕ => model h ^ m) atTop (𝓝 (limitModel h)) := by
  have hu : Tendsto (fun m : ℕ => fun i => (values h i : ℂ) ^ m) atTop (𝓝 (keep h)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    by_cases hi : values h i = 1
    · simp only [keep, hi, ite_true, Complex.ofReal_one, one_pow]
      exact tendsto_const_nhds
    · have hl := lt_of_le_of_ne (values_le_one h i) hi
      have hn := tendsto_pow_atTop_nhds_zero_of_lt_one (values_nonneg h i) hl
      simpa only [keep, hi, ↓reduceIte, Function.comp_def, Complex.ofReal_pow, Complex.ofReal_zero]
        using (Complex.continuous_ofReal.tendsto _).comp hn
  simp only [model_power, limitModel]
  exact (spectral_continuous h).continuousAt.tendsto.comp hu

open scoped Classical in
theorem spectral_rank (h : Supported V) (u : X × X → ℂ) :
    (spectral h u).rank = (Finset.univ.filter fun i => u i ≠ 0).card := by
  unfold spectral
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star]
  simp [-isUnit_iff_ne_zero, -Unitary.coe_star, Matrix.rank_diagonal, Fintype.card_subtype]

theorem power_rank (h : Supported V) (m : ℕ) (hm : 0 < m) :
    (model h ^ m).rank = (Finset.univ.filter fun i => values h i ≠ 0).card := by
  classical
  rw [model_power, spectral_rank]
  congr 1
  ext i
  simp [pow_eq_zero_iff hm.ne']

theorem limit_rank (h : Supported V) :
    (limitModel h).rank = (Finset.univ.filter fun i => values h i = 1).card := by
  classical
  rw [limitModel, spectral_rank]
  congr 1
  ext i
  by_cases hi : values h i = 1 <;> simp [keep, hi]

theorem projection_iff_rank (h : Supported V) (m : ℕ) (hm : 0 < m) :
    IsProjection V ↔ (model h ^ m).rank = (limitModel h).rank := by
  rw [projection_iff_values h, power_rank h m hm, limit_rank h]
  constructor
  · intro hp
    congr 1
    ext i
    rcases hp i with hi | hi <;> simp [hi]
  · intro he i
    let f := Finset.univ.filter (fun j => values h j = 1)
    let g := Finset.univ.filter (fun j => values h j ≠ 0)
    have hfg : f ⊆ g := by
      intro j hj
      have hj' : values h j = 1 := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hj']⟩
    have hg : g = f := (Finset.eq_of_subset_of_card_le hfg he.le).symm
    by_cases hi : values h i = 0
    · exact Or.inl hi
    · have hi' : i ∈ g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      rw [hg] at hi'
      exact Or.inr (Finset.mem_filter.mp hi').2

end Holant.Channel
