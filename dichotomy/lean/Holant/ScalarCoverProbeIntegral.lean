import Holant.ScalarCoverProbeRay

/-! A protected norm and a reciprocal lift of the action make
nonvanishing of a physical Pauli expectation equivalent to the
projective equality tested over the residue field. -/

set_option autoImplicit false
set_option maxHeartbeats 290000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix Quadratic Descent
open scoped Classical


variable {K A : Type} [Field K] [Fintype A]

theorem ProbeRay.expectation {x y : A → K} {M : Matrix A A K}
    (follow : Follows x y M) (norm : y ⬝ᵥ x = 1) :
    ProbeRay x (M *ᵥ x) ↔ y ⬝ᵥ (M *ᵥ x) ≠ 0 := by
  constructor
  · rintro ⟨_,c,nc,eq⟩
    rwa [Follows.value_of_eigen norm eq]
  · intro live
    refine ⟨?_,_,live,follow live⟩
    intro gone
    rw [gone,dotProduct_zero] at norm
    exact zero_ne_one norm

variable [DecidableEq A] (ν : Place K) (f g : A → ν.A) (U V : Matrix A A ν.A)

theorem probe_integral_test (undo : V * U = 1) (mass : ν.reduce (g ⬝ᵥ f) ≠ 0)
    (follow : Follows (ν.A.subtype ∘ f)
      ((ν.A.subtype (g ⬝ᵥ f))⁻¹ • (ν.A.subtype ∘ g)) (U.map ν.A.subtype)) :
    ProbeRay (ν.reduce ∘ f) (U.map ν.reduce *ᵥ (ν.reduce ∘ f)) ↔
      ν.A.subtype (g ⬝ᵥ (U *ᵥ f)) ≠ 0 := by
  have unit : IsUnit (g ⬝ᵥ f) := by
    rw [ν.A.valuation_eq_one_iff]
    exact (ν.unit_iff _).mp mass
  let t := unit.unit
  have inv : ν.A.subtype t.inv = (ν.A.subtype (g ⬝ᵥ f))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul,show t.inv * (g ⬝ᵥ f) = 1 from t.inv_val,map_one])
  have scale : ν.A.subtype ∘ (t.inv • g) =
      (ν.A.subtype (g ⬝ᵥ f))⁻¹ • (ν.A.subtype ∘ g) := by
    funext i
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul,inv]
  have test := Follows.specialize ν.A.subtype ν.A.subtype_injective ν.reduce U f (t.inv • g)
    (scale.symm ▸ follow)
  have norm : (ν.reduce ∘ (t.inv • g)) ⬝ᵥ (ν.reduce ∘ f) = 1 := by
    rw [← Follows.read,smul_dotProduct,smul_eq_mul,show t.inv * (g ⬝ᵥ f) = 1 from t.inv_val,map_one]
  have live : U.map ν.reduce *ᵥ (ν.reduce ∘ f) ≠ 0 := by
    intro gone
    have back := congrArg (fun u => V.map ν.reduce *ᵥ u) gone
    have inverse : V.map ν.reduce * U.map ν.reduce = 1 := by
      rw [← Matrix.map_mul,undo,Matrix.map_one] <;> simp
    rw [Matrix.mulVec_mulVec,inverse,Matrix.one_mulVec,Matrix.mulVec_zero] at back
    rw [back,dotProduct_zero] at norm
    exact zero_ne_one norm
  obtain ⟨z,top,low,nz⟩ := Follows.integral_expectation ν f g U mass follow test norm
    (fun _ => Iff.rfl) live
  have n : ν.A.subtype (g ⬝ᵥ f) ≠ 0 := (Units.map ν.A.subtype.toMonoidHom t).ne_zero
  rw [ProbeRay.expectation test norm,← low,nz,top]
  exact ⟨fun h z => h (by rw [z,zero_div]),fun h => div_ne_zero h n⟩

theorem probe_book_expectation (undo : V * U = 1) (mass : ν.reduce (g ⬝ᵥ f) ≠ 0)
    (dual : ν.A.subtype ∘ g = star (ν.A.subtype ∘ f))
    {M : Matrix A A ℂ} (phase : ℂˣ) (up : U.map ν.A.subtype = (phase : ℂ) • M)
    (follow : Follows (ν.A.subtype ∘ f) (Follows.dualOf (ν.A.subtype ∘ f)) M) :
    ProbeRay (ν.reduce ∘ f) (U.map ν.reduce *ᵥ (ν.reduce ∘ f)) ↔
      Follows.dualOf (ν.A.subtype ∘ f) ⬝ᵥ (M *ᵥ (ν.A.subtype ∘ f)) ≠ 0 := by
  have n : ν.A.subtype (g ⬝ᵥ f) ≠ 0 :=
    fun h => mass (by rw [ν.A.subtype_injective (h.trans (map_zero _).symm),map_zero])
  rw [probe_integral_test ν f g U V undo mass]
  · rw [Follows.read,Follows.act,up,Matrix.smul_mulVec,dotProduct_smul,
      Follows.dualOf_dot,← dual,← Follows.read ν.A.subtype g f]
    simp [phase.ne_zero,smul_eq_mul]
    exact fun _ h => n (by rw [h,map_zero])
  · rw [up,Follows.read,dual]
    exact follow.scaled _

end Holant.Oracle.Chart.Weyl
