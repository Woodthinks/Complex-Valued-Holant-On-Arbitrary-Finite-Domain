import Framework.Torsion
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Instances.Matrix

/-! Compact torsion monoids over the complex numbers. Finite trace
separation needs only torsion. Baire category then replaces the bound on
the degree of a common field of coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Holant.Framework.Torsion
open Matrix Polynomial Set

variable {D : Type} [Fintype D] [DecidableEq D]

theorem countable (S : Submonoid (Matrix D D ℂ)) (per : ∀ A ∈ S, Period A) :
    Countable S := by
  classical
  let R := fun k : ℕ => {z : ℂ | (X^(k+1) - C 1 : Polynomial ℂ).IsRoot z}
  let T := ⋃ k, R k
  have ct : T.Countable := Set.countable_iUnion fun k =>
    (Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero
      (Nat.succ_pos k) (1 : ℂ))).countable
  let _ : Countable T := ct.to_subtype
  have co : (trace '' (S : Set (Matrix D D ℂ))).Countable := by
    apply (Set.countable_range (fun v : D → T => ∑ i, (v i).val)).mono
    rintro _ ⟨A,hA,rfl⟩
    obtain ⟨v, hv, hr⟩ := Spectrum.exists_traceSpectrum A
    have mem (i : D) : v i ∈ T := by
      have e : v i ∈ A.charpoly.roots := by
        rw [hr, Multiset.mem_map]
        exact ⟨i,Finset.mem_univ _,rfl⟩
      obtain ⟨k,hk,h⟩ := root_pow_one (per A hA) e
      apply Set.mem_iUnion.mpr
      refine ⟨k-1,?_⟩
      change (X^(k-1+1) - C 1 : Polynomial ℂ).IsRoot (v i)
      rw [Nat.sub_add_cancel hk,Polynomial.IsRoot.def,eval_sub,eval_pow,eval_X,eval_C,h,sub_self]
    refine ⟨fun i => ⟨v i,mem i⟩,?_⟩
    simpa only [pow_one] using (hv 1).symm
  let _ : Countable ↥(trace '' (S : Set (Matrix D D ℂ))) := co.to_subtype
  obtain ⟨T,f,h⟩ := separating S per
  exact h.countable

theorem isolated (S : Submonoid (Matrix D D ℂ)) [BaireSpace S]
    (per : ∀ A ∈ S, Period A) : DiscreteTopology S := by
  have _ := countable S per
  obtain ⟨g,x,hx⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun a : S => ({a} : Set S)) (fun _ => isClosed_singleton)
    (by ext; simp)
  have eg : interior ({g} : Set S) = {g} := by
    have eq := Set.mem_singleton_iff.mp (interior_subset hx)
    exact subset_antisymm interior_subset (singleton_subset_iff.mpr (eq ▸ hx))
  have go : IsOpen ({g} : Set S) := eg ▸ isOpen_interior
  rw [discreteTopology_iff_isOpen_singleton]
  intro b
  obtain ⟨n,hn,eh⟩ := per _ b.property
  have bp : b^(n-1)*b = (1 : S) := by
    rw [← pow_succ,Nat.sub_add_cancel hn]
    exact Subtype.ext eh
  have u (a : S) : IsUnit a := by
    obtain ⟨k,hk,h⟩ := per _ a.property
    have ak : a ^ k = (1 : S) := Subtype.ext h
    exact ⟨⟨a,a^(k-1),by rw [← pow_succ',Nat.sub_add_cancel hk,ak],
      by rw [← pow_succ,Nat.sub_add_cancel hk,ak]⟩,rfl⟩
  let m := g * b^(n-1)
  have e : m * b = g := by unfold m; rw [mul_assoc,bp,mul_one]
  have cont : Continuous (fun a : S => m * a) := continuous_const.mul continuous_id
  have pre : (fun a : S => m * a) ⁻¹' {g} = {b} := by
    ext a
    exact (show m*a=g ↔ a=b from by rw [← e,(u m).mul_right_inj])
  rw [← pre]
  exact go.preimage cont

end Holant.Framework.Torsion
