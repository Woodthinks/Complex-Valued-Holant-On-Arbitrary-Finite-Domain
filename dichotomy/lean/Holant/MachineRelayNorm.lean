import Holant.MachinePureApply
import Holant.MachineWeylReflect
import Holant.MachineRelayCut

/-!
# Normalized pairs from independently scaled integral lifts

The local ket and dual can acquire unrelated nonzero factors from
the separation of the pure pairs. Dividing the dual by their actual
pairing restores the eigenline equations. The primal tensor is
unchanged and retains the correct contraction scalar.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Pauli.Projective
open Matrix Channel Quadratic Oracle.Chart Oracle.Chart.Weyl

variable {I R K Ω : Type} [Fintype I] [DecidableEq I] [CommRing R] [Field K] [Field Ω]
  {D G L : I → Type}
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Nonempty (D i)]
  [∀ i, Fintype (G i)] [∀ i, AddCommGroup (G i)]
  (T : ∀ i, Projective (D i) (G i))
  {U V : ∀ i, Op (D i)}
  {x y : (∀ i, D i) → ℂ}

theorem residue_pair (u : R →+* ℂ) (hu : Function.Injective u)
    (ρ : R →+* Ω) (unit : ∀ z, ρ z ≠ 0 → IsUnit z) (θ : K →+* Ω)
    (f g : (∀ i, D i) → R) (m : ρ (g ⬝ᵥ f) ≠ 0)
    {f' g' : (∀ i, D i) → K}
    (rf : ρ ∘ f = θ ∘ f') (rg : ρ ∘ g = θ ∘ g')
    (hg : ProductTest (D := D) (fun i => (T i).lineProjector) x y) (hn : y ⬝ᵥ x = 1)
    (uv : ∀ i, U i * V i = 1) (vu : ∀ i, V i * U i = 1)
    {a b : ℂ}
    (hf : u ∘ f = a • (Oracle.Chart.Weyl.kron U *ᵥ x))
    (hd : u ∘ g = b • (y ᵥ* Oracle.Chart.Weyl.kron V))
    {P : ∀ i, G i → Relay.Label (D i) K}
    (hp : ∀ i j, Relay.Source u ρ θ ((T i).changed (U i) (V i) j) (P i j))
    {Q : ∀ i, L i → Relay.Label (D i) K}
    (cover : ∀ i k, Q i k = 0 ∨ ∃ j, Q i k = P i j) :
    ProductTest Q f' ((g' ⬝ᵥ f')⁻¹ • g') ∧
      ((g' ⬝ᵥ f')⁻¹ • g') ⬝ᵥ f' = 1 := by
  choose A ha hb using hp
  obtain ⟨t,ht⟩ := unit _ m
  have h₁ : u (g ⬝ᵥ f) = b * a := by
    rw [Follows.read,hf,hd,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      ← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,kron_mul]
    simp only [vu,kron_one,Matrix.one_mulVec,hn,mul_one]
  have h₂ : u t.inv * b * a = 1 := by
    rw [mul_assoc,← h₁,← ht,← map_mul,t.inv_val,map_one]
  have hg₀ : u ∘ (t.inv • g) = (u t.inv * b) • (y ᵥ* Oracle.Chart.Weyl.kron V) := by
    rw [← smul_smul,← hd]
    ext
    simp
  have c (i j) : (Q i j).map θ = 0 ∨ ∃ t, (Q i j).map θ = (A i t).map ρ := by
    rcases cover i j with h|⟨l,h⟩
    · exact .inl (by simp [h])
    exact .inr ⟨l,by rw [h,hb]⟩
  have z := reduced_test T u hu ρ f (t.inv • g) A (Q := fun i j => (Q i j).map θ)
    hg hn uv vu h₂ hf hg₀ ha c
  have e : ρ t.inv = θ ((g' ⬝ᵥ f')⁻¹) := by
    have d : θ (g' ⬝ᵥ f') = ρ t.val := by rw [ht,Follows.read,Follows.read,rf,rg]
    rw [map_inv₀,d]
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul,t.inv_val,map_one])
  have e' : ρ ∘ (t.inv • g) = θ ∘ ((g' ⬝ᵥ f')⁻¹ • g') := by
    ext k
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul,e]
    exact congrArg (_ * ·) (congrFun rg k)
  rw [rf,e'] at z
  exact ⟨ProductTest.reflect θ z.1,norm_reflect θ z.2⟩

end Holant.Pauli.Projective
