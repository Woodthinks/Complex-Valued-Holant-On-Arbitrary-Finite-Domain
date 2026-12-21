import Framework.Interpolation
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.LinearAlgebra.Vandermonde

/-! A degree-sensitive simultaneous extraction rule. It works for
entrywise polynomials, including coordinates of smaller degree. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Holant.Framework.Interpolate
open Polynomial Holant.Interpolation Module

def samples (d : ℕ) : ℂ[X] →ₗ[ℂ] (Fin (d+1) → ℂ) where
  toFun p i := p.eval (i.val:ℂ)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp [Polynomial.smul_eq_C_mul]

theorem leading (d : ℕ) :
    ∃ c : Fin (d+1) → ℂ, ∀ p : ℂ[X], p.natDegree ≤ d →
      p.coeff d = ∑ i, c i * p.eval (i.val:ℂ) := by
  let S := degreeLE ℂ d
  let E := (samples d).comp S.subtype
  let L := (lcoeff ℂ d).comp S.subtype
  have emb : Function.Injective E := by
    intro p q he
    refine Subtype.ext (Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _
      (f := fun i : Fin (d+1) => (i.val : ℂ)) ?_ (fun i => congrFun he i) ?_)
    · exact fun i j h => Fin.ext (Nat.cast_injective (R := ℂ) h)
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (max_le
        (natDegree_le_of_degree_le (mem_degreeLE.mp p.property))
        (natDegree_le_of_degree_le (mem_degreeLE.mp q.property)))
  obtain ⟨φ,hφ⟩ := LinearMap.dualMap_surjective_of_injective emb L
  refine ⟨fun i => φ (Pi.basisFun ℂ _ i),fun p hp => ?_⟩
  let q : S := ⟨p,mem_degreeLE.mpr (degree_le_of_natDegree_le hp)⟩
  change L q = _
  rw [← hφ]
  change φ (E q) = _
  have z := congrArg φ ((Pi.basisFun ℂ _).sum_repr (E q))
  rw [← z,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,Pi.basisFun_repr,smul_eq_mul,mul_comm]
  rfl

theorem leading_power {I : Type} {d : ℕ} (p : I → ℂ[X]) (h : ∀ i, (p i).natDegree ≤ d) (r : ℕ) :
    ∃ c : Fin (r*d+1) → ℂ, power r (fun i => (p i).coeff d) =
      ∑ j : Fin (r*d+1), c j • power r (fun i => (p i).eval (j.val:ℂ)) := by
  obtain ⟨c,e⟩ := leading (r*d)
  refine ⟨c,?_⟩
  funext y
  have le := natDegree_prod_le Finset.univ (fun i => p (y i))
  have bd : (∏ i, p (y i)).natDegree ≤ r*d := le.trans (by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h (y i))))
  have eq := e _ bd
  have ec := coeff_prod_of_natDegree_le Finset.univ (fun i => p (y i)) d (fun i _ => h _)
  rw [Finset.card_univ,Fintype.card_fin] at ec
  rw [ec] at eq
  simpa only [power,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,eval_prod] using eq

end Holant.Framework.Interpolate
