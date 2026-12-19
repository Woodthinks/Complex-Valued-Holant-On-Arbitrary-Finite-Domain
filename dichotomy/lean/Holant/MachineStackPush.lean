import Holant.MachineTransportControl
import Holant.MachineStackCoordinates
import Holant.ClassicalRegister

/-!
# The second matrix register from a ket

The range of the stacked trace projector consists of the vectorized
push operators. Dividing by the full left marginal identifies these
operators with the matched register, up to a product change on the
two doubled positions. Only the range matters, so a scalar used to
normalize the certified register does not enter the computation.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Transport

open Matrix Channel Oracle.Chart
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z T : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
  {R : Op ((X × Y) × Z)} {c : ℂ} {M : Blocks (X × Y) Z}
  {H H' : Op X} {G G' : Op Y}
  {J : Op ((X × X) × (Y × Y))}

theorem denominators (hc : c ≠ 0) (h : M.rho = c • R)
    (hl : (left M.rho).PosDef) (D : Op (X × Y)) :
    D ∈ space M ↔ ∃ E, D * left R = contraction R E := by
  constructor
  · intro hd
    obtain ⟨_,E,g⟩ := from_space M hd
    have y := (tests _ _ _).mp g 1
    rw [Change.contraction_id,Matrix.mul_one,h,left_smul,Matrix.mul_smul,contraction_smul] at y
    exact ⟨E,smul_right_injective _ hc y⟩
  · rintro ⟨E,hE⟩
    have z : D * left M.rho = contraction M.rho E := by
      rw [h,left_smul,Matrix.mul_smul,hE,contraction_smul]
    have w := normalized M E
    rwa [← z,Matrix.mul_assoc,one_side,total,MatchedSpace.block_sum M hl,Matrix.mul_one] at w

theorem register_space (hc : c ≠ 0) (h : M.rho = c • R) (hl : (left M.rho).PosDef)
    (hp : left R = (H * H) ⊗ₖ (G * G))
    (hH : H' * H = 1) (hG : G' * G = 1) (hj : Change.Communicates R H G J)
    (D : Op (X × Y)) :
    Stack.vector D ∈ LinearMap.range J.mulVecLin ↔
      (H ⊗ₖ G) * D * (H' ⊗ₖ G') ∈ space M := by
  change Change.vector D ∈ LinearMap.range J.mulVecLin ↔ _
  rw [hj,denominators hc h hl,hp,Matrix.mul_assoc _ (H' ⊗ₖ G'),← Matrix.mul_kronecker_mul,
    ← Matrix.mul_assoc H',← Matrix.mul_assoc G',hH,hG,Matrix.one_mul,Matrix.one_mul]

variable {F : Matrix ((X × Y) × Z) T ℂ}
  {U V : Op X} {S L : Op Y} {W W' : Op Z} {A A' : Op T}

theorem ket_space (hc : c ≠ 0) (h : M.rho = c • R) (hl : (left M.rho).PosDef)
    (hr : R = F * Fᴴ) (D : Op (X × Y)) :
    D ∈ space M ↔ Pushed F D := by
  rw [equivalent M,total,MatchedSpace.block_sum M hl,Matrix.mul_one,and_iff_right rfl,h]
  have v (E) : Push (c • R) D E ↔ Push R D E := by
    unfold Push
    rw [Matrix.mul_smul,Matrix.mul_smul]
    exact (smul_right_injective _ hc).eq_iff
  simp only [v]
  simp only [hr,pure]
  constructor
  · rintro ⟨E,hE⟩
    exact ⟨Eᵀ,hE⟩
  · rintro ⟨E,hE⟩
    exact ⟨Eᵀ,by rwa [Matrix.transpose_transpose]⟩

theorem stacked [DecidableEq T] (hc : c ≠ 0) (h : M.rho = c • R) (hl : (left M.rho).PosDef)
    (hr : R = F * Fᴴ) (hp : left R = (H * H) ⊗ₖ (G * G))
    (hH : H' * H = 1) (hG : G' * G = 1) (hj : Change.Communicates R H G J)
    (uv : U * V = 1) (vu : V * U = 1) (sl : S * L = 1) (ls : L * S = 1)
    (ww : W * W' = 1) (ww' : W' * W = 1) (aa : A * A' = 1)
    {Q : Op ((X × Y) × (X × Y))}
    (hq : Projection (fun D => Pushed (((U ⊗ₖ S) ⊗ₖ W) * F * A) D) Q)
    (D : Op (X × Y)) :
    Stack.vector D ∈ LinearMap.range J.mulVecLin ↔
      Stack.vector (((U * H) ⊗ₖ (S * G)) * D * ((H' * V) ⊗ₖ (G' * L))) ∈
        LinearMap.range (Stack.stack Q).mulVecLin := by
  have i : (U ⊗ₖ S) * (V ⊗ₖ L) = 1 := by
    rw [← Matrix.mul_kronecker_mul,uv,sl,Matrix.one_kronecker_one]
  have j : (V ⊗ₖ L) * (U ⊗ₖ S) = 1 := by
    rw [← Matrix.mul_kronecker_mul,vu,ls,Matrix.one_kronecker_one]
  rw [register_space hc h hl hp hH hG hj,ket_space hc h hl hr,Stack.range hq,
    Matrix.mul_kronecker_mul,Matrix.mul_kronecker_mul]
  simpa only [Matrix.mul_assoc] using
    (Pushed.equivalent (D := (H ⊗ₖ G) * D * (H' ⊗ₖ G')) (F := F) i j ww ww' aa).symm

end Holant.Pauli.Transport
