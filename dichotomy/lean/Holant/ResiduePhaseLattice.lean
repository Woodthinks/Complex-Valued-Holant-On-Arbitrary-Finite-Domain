import Holant.ResiduePhaseCircle

/-! The finitely generated additive subgroup of logarithms is free.
One argument for each generator gives a single rational-linear change
preserving all integral products and hence all toral relations. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Descent.Place
open Channel Channel.Filtration.ReplayOp
open scoped Classical
variable {K : Type} [Field K] {v : Place K}

def integralLogs (v : Place K) : AddSubgroup ℂ where
  carrier := {z | Good v (Complex.exp z)}
  zero_mem' := by simp [Good]
  add_mem' := by
    intro x y hx hy
    rw [Set.mem_ofPred_eq,Complex.exp_add]
    exact Good.mul hx hy
  neg_mem' := by
    intro x hx
    rw [Set.mem_ofPred_eq,Complex.exp_neg]
    exact Good.inv hx

def PhaseRead (v : Place K) (z : ℂ) (t : ℝ) : Prop :=
  ∃ a : K, a ≠ 0 ∧ v.ReadsScalar (Complex.exp z) a ∧ v.ReadsScalar (angleUnit t) a

def coherentLogs (v : Place K) (L : ℂ →+ ℝ) : AddSubgroup ℂ where
  carrier := {z | v.PhaseRead z (L z)}
  zero_mem' := by
    refine ⟨1,one_ne_zero,?_,?_⟩
    · simpa only [Complex.exp_zero] using ReadsScalar.one v
    · simpa [angleUnit] using ReadsScalar.one v
  add_mem' := by
    rintro x y ⟨a,ha,x₁,x₂⟩ ⟨b,hb,y₁,y₂⟩
    refine ⟨a*b,mul_ne_zero ha hb,?_,?_⟩
    · rw [Complex.exp_add]
      exact x₁.mul y₁
    · rw [map_add,angleUnit,Complex.ofReal_add,add_mul,Complex.exp_add]
      exact x₂.mul y₂
  neg_mem' := by
    rintro x ⟨a,ha,x₁,x₂⟩
    refine ⟨a⁻¹,inv_ne_zero ha,?_,?_⟩
    · rw [Complex.exp_neg]
      exact x₁.inv ha
    · rw [map_neg,angleUnit,Complex.ofReal_neg,neg_mul,Complex.exp_neg]
      exact x₂.inv ha

theorem coherent_on_finite (sep : ∃ u : ℂ,v.ReadsScalar u 1 ∧ v.ReadsScalar (star u) 0)
    {s : Set ℂ} (small : s.Finite) (good : ∀ z ∈ s,Good v (Complex.exp z)) :
    ∃ L : ℂ →ₗ[ℚ] ℝ, ∀ z ∈ s,v.PhaseRead z (L z) := by
  let T := Submodule.span ℤ s
  have inside : T ≤ (v.integralLogs).toIntSubmodule :=
    Submodule.span_le.mpr (fun z hz => good z hz)
  let _ : Module.Finite ℤ T := Module.Finite.of_fg (Submodule.fg_span small)
  obtain ⟨n,g,span⟩ := Module.Finite.exists_fin (R := ℤ) (M := T)
  let _ : Module.Free ℤ T := Module.free_of_finite_type_torsion_free span
  let b := Module.Free.chooseBasis ℤ T
  let _ := Module.Finite.finite_basis b
  let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ T)
  have coord (i : Module.Free.ChooseBasisIndex ℤ T) : ∃ t,v.PhaseRead (b i).val t := by
    have h : Good v (Complex.exp (b i).val) := inside (b i).property
    obtain ⟨a,ha,read⟩ := ReadsScalar.exists_of_good h
    obtain ⟨t,ht⟩ := read.angle sep ha
    exact ⟨t,a,ha,read,ht⟩
  choose t ht using coord
  let A : T →ₗ[ℤ] ℝ := b.constr ℤ t
  obtain ⟨L,extend⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom
    T.subtype.toAddMonoidHom (fun _ _ e => Subtype.ext e) A.toAddMonoidHom
  have basis_read (i : Module.Free.ChooseBasisIndex ℤ T) : (b i).val ∈ v.coherentLogs L := by
    have eq : L (b i).val = A (b i) := DFunLike.congr_fun extend (b i)
    change v.PhaseRead (b i).val (L (b i).val)
    rw [eq,show A (b i) = t i from b.constr_basis ℤ t i]
    exact ht i
  refine ⟨L.toRatLinearMap,fun z hz => ?_⟩
  let x : T := ⟨z,Submodule.subset_span hz⟩
  have ex : ∑ i,b.repr x i • (b i).val = z := by
    simpa only [map_sum,map_smul,Submodule.subtype_apply] using congrArg T.subtype (b.sum_repr x)
  change z ∈ v.coherentLogs L
  rw [← ex]
  exact (v.coherentLogs L).sum_mem fun i _ => (v.coherentLogs L).zsmul_mem (basis_read i) _

end Holant.Descent.Place
