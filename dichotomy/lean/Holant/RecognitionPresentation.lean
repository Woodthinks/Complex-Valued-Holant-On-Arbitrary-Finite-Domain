import Holant.RecognitionBasis

/-! Every finite family of algebraic numbers has an integer presentation.
The same denominator clears the coordinates of the unit, the products
of basis vectors and all the given numbers. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Recognition

private theorem integral_vectors {n : ℕ} {I : Type} [Fintype I]
    (E : IntermediateField ℚ ℂ) (B : Module.Basis (Fin n) ℚ E) (v : I → E) :
    ∃ a : ℤ, a ≠ 0 ∧ ∃ c : I → Fin n → ℤ,
      ∀ i, decode (fun j => E.val (B j)) (c i) = (a : ℂ) * E.val (v i) := by
  obtain ⟨a,ha,c,hc⟩ := Coordinates.clear_rationals
    (fun p : I × Fin n => B.equivFun (v p.1) p.2)
  refine ⟨a,ha,fun i j => c (i,j),fun i => ?_⟩
  have hv : ∑ j, (B.equivFun (v i) j : ℂ) * E.val (B j) = E.val (v i) := by
    calc
      _ = E.val (B.equivFun.symm (B.equivFun (v i))) := by
        rw [Module.Basis.equivFun_symm_apply,map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_def,map_mul,AlgHom.commutes,eq_ratCast]
      _ = _ := by rw [LinearEquiv.symm_apply_apply]
  rw [decode,← hv,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := congrArg (fun q : ℚ => (q : ℂ)) (hc (i,j))
  simp only [Rat.cast_intCast,Rat.cast_mul] at h
  rw [h,mul_assoc]

theorem presentation {ι : Type} [Fintype ι] (x : ι → ℂ)
    (hx : ∀ i, IsAlgebraic ℚ (x i)) :
    ∃ (t : Tables ι) (b : Fin t.n → ℂ), Presents t b x := by
  classical
  let E := IntermediateField.adjoin ℚ (Set.range x)
  let _ : Finite (Set.range x) := (Set.finite_range x).to_subtype
  let _ : FiniteDimensional ℚ E := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro _ ⟨i,rfl⟩
    exact (hx i).isIntegral
  let n := Module.finrank ℚ E
  let B : Module.Basis (Fin n) ℚ E := Module.finBasis ℚ E
  let y : ι → E := fun i => ⟨x i,IntermediateField.subset_adjoin ℚ (Set.range x) ⟨i,rfl⟩⟩
  let v : Option ((Fin n × Fin n) ⊕ ι) → E
    | none => 1
    | some (.inl (i,j)) => B i * B j
    | some (.inr i) => y i
  obtain ⟨a,ha,c,hc⟩ := integral_vectors E B v
  let t : Tables ι := {
    n := n
    denom := a
    unit := c none
    prod := fun i j => c (some (.inl (i,j)))
    coord := fun i => c (some (.inr i)) }
  refine ⟨t,fun j => E.val (B j),?_,ha,?_,?_,?_⟩
  · exact B.linearIndependent.map' E.val.toLinearMap
      (LinearMap.ker_eq_bot.mpr E.val.injective)
  · exact (hc none).trans (mul_one _)
  · exact fun i j => hc (some (.inl (i,j)))
  · exact fun i => hc (some (.inr i))

end Holant.Oracle.Recognition
