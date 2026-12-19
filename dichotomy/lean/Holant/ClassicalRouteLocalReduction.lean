import Holant.ClassicalRouteIntegral
import Holant.ClassicalResidueRestriction

/-! A one-visit comparison can be certified by integral coefficient
matrices on the fitted slots. For a reset, only the two projections
and the reciprocal of the target trace are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Pauli.Route
open Matrix ClassicalSum.Cycle Transition

variable {X K O : Type} [Fintype X] [DecidableEq X] [Field K] [CommRing O]

namespace Coordinates
variable (a b : Coordinates X K) (M N P Q : Matrix X X K)

theorem reframe_conjugation :
    a.reframe b (C M N) = C (a.U * M * b.V) (b.U * (N * a.V)) := by
  simp only [reframe,direct,inverse,C_mul_C]

theorem reframe_reset :
    a.reframe b (Z P Q) = Z (a.U * P * a.V) (b.U * Q * b.V) := by
  have h : Q.trace = (b.U * Q * b.V).trace := by
    rw [Matrix.trace_mul_comm (b.U * Q) b.V,← Matrix.mul_assoc,b.vu,Matrix.one_mul]
  rw [reframe,direct,inverse,C_mul_Z_explicit,
    Z_mul_C_explicit _ _ (b.U * Q * b.V) b.V b.U h]
  rfl

end Coordinates

variable {φ : O →+* ℂ} {ρ : O →+* K} {a b : Coordinates X ℂ}
  {M N P Q : Matrix X X ℂ} {A B : Matrix X X O}

theorem Rel.conjugation
    (hM : A.map φ = a.U * M * b.V) (hN : B.map φ = b.U * (N * a.V)) :
    Rel φ ρ a b (C M N) (C (A.map ρ) (B.map ρ)) := by
  let T : MapOn X O := Matrix.of fun i j => A i.1 j.1 * B j.2 i.2
  refine ⟨T,?_,?_⟩
  · rw [a.reframe_conjugation b,← hM,← hN]
    ext i j
    simp only [T,Matrix.map_apply,Matrix.of_apply,ClassicalSum.Cycle.conjugation,map_mul]
  · ext i j
    simp only [T,Matrix.map_apply,Matrix.of_apply,ClassicalSum.Cycle.conjugation,map_mul]

theorem Rel.reset (hP : A.map φ = a.U * P * a.V) (hQ : B.map φ = b.U * Q * b.V)
    (q : O) (hq : q * B.trace = 1) :
    Rel φ ρ a b (Z P Q) (Z (A.map ρ) (B.map ρ)) := by
  have inv {F : Type} [Field F] (ι : O →+* F) : ι q = ((B.map ι).trace)⁻¹ := by
    have ht : (B.map ι).trace = ι B.trace := by
      simp only [Matrix.trace,Matrix.diag_apply,Matrix.map_apply,map_sum]
    have h : ι q * (B.map ι).trace = 1 := by rw [ht,← map_mul,hq,map_one]
    have hne : (B.map ι).trace ≠ 0 := right_ne_zero_of_mul (h.trans_ne one_ne_zero)
    rw [← one_div]
    exact (eq_div_iff hne).mpr h
  let T : MapOn X O := Matrix.of fun i j => A i.1 i.2 * B j.2 j.1 * q
  refine ⟨T,?_,?_⟩
  · rw [a.reframe_reset b,← hP,← hQ]
    ext i j
    simp only [T,Matrix.map_apply,Matrix.of_apply,Z,map_mul,inv φ]
  · ext i j
    simp only [T,Matrix.map_apply,Matrix.of_apply,Z,map_mul,inv ρ]

open ClassicalSum.Family in
theorem Rel.restrict {L : Type} [Field L] (r : O →+* L) (j : K →+* L)
    {T : Map X X} {R : MapOn X K} (h : Rel φ r a b T (R.map j)) :
    Rel (φ.comp (residueDomain r j).subtype) (residueRestrict r j) a b T R := by
  obtain ⟨A,hA,hR⟩ := h
  let B : MapOn X (residueDomain r j) :=
    Matrix.of fun x y => ⟨A x y,⟨R x y,(congrFun (congrFun hR x) y).symm⟩⟩
  refine ⟨B,?_,?_⟩
  · exact hA
  · ext x y
    apply j.injective
    rw [Matrix.map_apply,map_residueRestrict r j]
    exact congrFun (congrFun hR x) y

end Holant.Pauli.Route
