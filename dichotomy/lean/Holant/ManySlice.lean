import Holant.ClassicalSites

/-! A separated factor has a nonzero scalar multiple of its pure
density as marginal. A one-position marginal is an update sum. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many.Select
open Matrix Pauli Pauli.Change Function
variable {D X I : Type} [Fintype I] [DecidableEq I] [Fintype D] [Nonempty D]
  {s : Finset I}

theorem pure (f : (I → D) → ℂ) (M : Change.Bundle (fun _ => D) s X)
    (g : X → ℂ) (h : (I → D) → ℂ) (hf : f ≠ 0)
    (e : ∀ a, f a = g (M.read a) * h a)
    (q : ∀ a b, (∀ i ∉ s, a i = b i) → h a = h b) :
    ∃ c : ℂ, c ≠ 0 ∧ reduced f M = c • vecMulVec g (star g) := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hf
  have hn : h a ≠ 0 := fun hz => ha (by rw [e,hz,mul_zero,Pi.zero_apply])
  let N := Change.Bundle.view (fun _ => D) sᶜ
  let w := fun z => h ((M.split N rfl).symm (M.read a,z))
  have hv (x z) : f ((M.split N rfl).symm (x,z)) = g x * w z := by
    obtain ⟨hx,hz⟩ := M.read_split N rfl x z
    rw [e,hx]
    congr 1
    apply q
    have eq := (N.eq _ _).mp (hz.trans (M.read_split N rfl (M.read a) z).2.symm)
    exact fun i hi => eq i (Finset.mem_compl.mpr hi)
  have hw : w (N.read a) ≠ 0 := by
    change h ((M.split N rfl).symm ((M.split N rfl) a)) ≠ 0
    rwa [Equiv.symm_apply_apply]
  refine ⟨∑ z, w z * star (w z),?_,?_⟩
  · simp only [Complex.star_def,Complex.mul_conj,← Complex.ofReal_sum,ne_eq,Complex.ofReal_eq_zero]
    exact (Finset.sum_pos' (fun i _ => Complex.normSq_nonneg (w i))
      ⟨N.read a, Finset.mem_univ _,Complex.normSq_pos.mpr hw⟩).ne'
  ext x y
  rw [reduced_entry f M N rfl,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => by
    rw [hv,hv,star_mul,vecMulVec_apply,Pi.star_apply]
    ring

abbrev rho (f : (I → D) → ℂ) (i : I) :=
  reduced f (Change.Bundle.one (fun _ => D) i)

theorem one_formula [DecidableEq D] (f : (I → D) → ℂ) (i : I) (x y : D) :
    rho f i x y =
      ∑ a : I → D, if a i = x then f a * star (f (update a i y)) else 0 := by
  let M := Change.Bundle.one (fun _ : I => D) i
  let N := Change.Bundle.view (fun _ => D) ({i} : Finset I)ᶜ
  let m := M.split N rfl
  change reduced f M x y = _
  rw [reduced_entry f M N rfl,← m.symm.sum_comp,Fintype.sum_prod_type]
  have hx (v : D) (z) : m.symm (v,z) i = v := (M.read_split N rfl v z).1
  have hy (v : D) (z) : update (m.symm (v,z)) i y = m.symm (y,z) := by
    apply m.injective
    rw [Equiv.apply_symm_apply]
    refine Prod.ext (update_self _ _ _) ?_
    exact (show N.read (update (m.symm (v,z)) i y) = N.read (m.symm (v,z)) from
      (N.eq _ _).mpr fun j hj => update_of_ne (by simpa using hj) _ _).trans (M.read_split N rfl v z).2
  simp only [hx,hy,← Finset.ite_sum_zero,Fintype.sum_ite_eq']
  rfl

end Holant.Many.Select
