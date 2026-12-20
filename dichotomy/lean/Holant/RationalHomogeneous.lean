import Holant.RationalBouquet
import Holant.BouquetScaling
import Holant.RationalDegreeInterpolation
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Homogeneous integer equations for the bouquet test. The passing
locus is stable under every complex scalar. Restricting a defining
equation to a line therefore shows that its homogeneous components
vanish separately on this locus. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Directed
open MvPolynomial

/-- A finite homogeneous system over the integers cuts out precisely
the passing four-port tensors. The equations may have different degrees. -/
theorem bouquet_homogeneous_integer_equations (D : Type) [Fintype D] [DecidableEq D]
    [Nonempty D] :
    ∃ L : Finset (MvPolynomial (Port → D) ℤ),
      (∀ f ∈ L, ∃ n : ℕ, f.IsHomogeneous n) ∧
      ∀ T : Four D, PassesBase T ↔ ∀ f ∈ L, eval₂ (algebraMap ℤ ℂ) T f = 0 := by
  classical
  obtain ⟨P,hP⟩ := bouquet_integer_equations D
  let L := P.biUnion fun p =>
    (Finset.range (p.totalDegree + 1)).image (fun n => homogeneousComponent n p)
  have mem (f) : f ∈ L ↔ ∃ p ∈ P, ∃ n ∈ Finset.range (p.totalDegree + 1),
      homogeneousComponent n p = f := by
    simp only [L,Finset.mem_biUnion,Finset.mem_image]
  refine ⟨L,?_,fun T => ⟨?_,?_⟩⟩
  · intro f hf
    obtain ⟨p,_,n,_,rfl⟩ := (mem f).mp hf
    exact ⟨n,homogeneousComponent_isHomogeneous n p⟩
  · intro h f hf
    obtain ⟨p,hp,n,hn,rfl⟩ := (mem f).mp hf
    refine Interpolation.vanish_degree_parts _ (fun i => homogeneousComponent i p)
      (fun i _ hd => (homogeneousComponent_isHomogeneous i p).degree_eq_sum_deg_support hd)
      T ?_ n hn
    intro a
    rw [sum_homogeneousComponent]
    exact (hP _).mp (h.smul a) p hp
  · intro h
    refine (hP T).mpr fun p hp => ?_
    calc
      _ = eval₂ (algebraMap ℤ ℂ) T
          (∑ n ∈ Finset.range (p.totalDegree + 1), homogeneousComponent n p) := by
        rw [sum_homogeneousComponent]
      _ = 0 := by
        rw [eval₂_sum]
        exact Finset.sum_eq_zero fun n hn => h _ ((mem _).mpr ⟨p,hp,n,hn,rfl⟩)

end Holant.Directed
