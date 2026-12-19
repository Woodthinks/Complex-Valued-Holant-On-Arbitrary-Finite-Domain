import Holant.ClassicalSplit
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Simultaneous eigenvectors and lifts on isotropic subgroups

Restricting successively to eigenspaces yields a common eigenvector.
Dividing the original representatives by their eigenvalues then removes
the entire projective multiplier on the isotropic subgroup.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Channel Matrix Quadratic Module.End
open scoped MatrixOrder ComplexOrder

variable {X I G : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype I] [Fintype G] [AddCommGroup G]

omit [DecidableEq X] [Fintype I] in
private theorem successive (A : I → Op X) (h : ∀ i j, A i * A j = A j * A i)
    (s : Finset I) :
    ∃ W : Submodule ℂ (X → ℂ), (∃ v ∈ W, v ≠ 0) ∧
      (∀ j, ∀ v ∈ W, A j *ᵥ v ∈ W) ∧
      ∀ i ∈ s, ∃ c : ℂ, ∀ v ∈ W, A i *ᵥ v = c • v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨⊤,⟨1,trivial,one_ne_zero⟩,fun _ _ _ => trivial,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨W,⟨v,hv,hv'⟩,hW,hs⟩ := ih
    let _ : Nontrivial W := ⟨⟨⟨v,hv⟩,0,fun he => hv' (congrArg Subtype.val he)⟩⟩
    let F : Module.End ℂ (X → ℂ) := (A i).mulVecLin
    obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue (F.restrict (hW i))
    obtain ⟨u,hu⟩ := hc.exists_hasEigenvector
    have he : F u = c • u.val := congrArg Subtype.val (mem_eigenspace_iff.mp hu.1)
    refine ⟨W ⊓ F.eigenspace c,⟨u,⟨u.property,mem_eigenspace_iff.mpr he⟩,
      fun hz => hu.2 (Subtype.ext hz)⟩,?_,?_⟩
    · intro j w hw
      have he' := mem_eigenspace_iff.mp hw.2
      change A i *ᵥ w = c • w at he'
      refine ⟨hW j w hw.1,mem_eigenspace_iff.mpr ?_⟩
      change A i *ᵥ (A j *ᵥ w) = _
      rw [Matrix.mulVec_mulVec,h,← Matrix.mulVec_mulVec,he',Matrix.mulVec_smul]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨c,fun _ hw => mem_eigenspace_iff.mp hw.2⟩
      · obtain ⟨d,hd⟩ := hs j hj
        exact ⟨d,fun w hw => hd w hw.1⟩

omit [DecidableEq X] in
theorem simultaneous (A : I → Op X) (h : ∀ i j, A i * A j = A j * A i) :
    ∃ (v : X → ℂ) (c : I → ℂ), v ≠ 0 ∧ ∀ i, A i *ᵥ v = c i • v := by
  obtain ⟨W,⟨v,hv,hv'⟩,_,hs⟩ := successive A h Finset.univ
  choose c hc using fun i => hs i (Finset.mem_univ i)
  exact ⟨v,c,hv',fun i => hc i v hv⟩

namespace Projective

variable (T : Projective X G)

structure Eigen (H : AddSubgroup G) where
  v : X → ℂ
  c : H → ℂ
  nz : v ≠ 0
  eig : ∀ i : H, T.U i *ᵥ v = c i • v

theorem exists_eigen {H : AddSubgroup G} (h : Isotropic T.chars H) : Nonempty (T.Eigen H) := by
  classical
  have hc (i j : H) : T.U i * T.U j = T.U j * T.U i := by
    rw [T.swap,show T.commutator i j = 1 from h i i.property j j.property,one_smul]
  obtain ⟨v,c,hv,he⟩ := simultaneous (fun i : H => T.U i) hc
  exact ⟨⟨v,c,hv,he⟩⟩

omit [Nonempty X] in
theorem preserve {U : Op X} (hU : Uᴴ * U = 1) (v w : X → ℂ) :
    star (U *ᵥ v) ⬝ᵥ U *ᵥ w = star v ⬝ᵥ w := by
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,hU,Matrix.one_mulVec]

omit [Nonempty X] in
theorem modulus {U : Op X} (hU : Uᴴ * U = 1) {v : X → ℂ} (hv : v ≠ 0)
    {c : ℂ} (he : U *ᵥ v = c • v) : star c * c = 1 := by
  have hm := preserve hU v v
  rw [he,star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc] at hm
  exact mul_right_cancel₀ (dotProduct_star_self_eq_zero.not.mpr hv) (hm.trans (one_mul _).symm)

namespace Eigen

variable {T : Projective X G} {H : AddSubgroup G} (E : T.Eigen H)

omit [Nonempty X] in
theorem magnitude (i : H) : star (E.c i) * E.c i = 1 := modulus (T.unit _) E.nz (E.eig i)

omit [Nonempty X] in
theorem costar (i : H) : E.c i * star (E.c i) = 1 := (mul_comm _ _).trans (E.magnitude i)

omit [Nonempty X] in
theorem nonzero (i : H) : E.c i ≠ 0 := by
  intro h
  have hm := E.magnitude i
  rw [h,mul_zero] at hm
  exact zero_ne_one hm

def lift (i : H) := star (E.c i) • T.U i

omit [Nonempty X] in
theorem fixed (i : H) : E.lift i *ᵥ E.v = E.v := by
  rw [lift,Matrix.smul_mulVec,E.eig,smul_smul,E.magnitude,one_smul]

omit [Nonempty X] in
theorem normalized (i : H) : E.c i • E.lift i = T.U i := by
  rw [lift,smul_smul,E.costar,one_smul]

omit [Nonempty X] in
theorem unitary (i : H) : (E.lift i)ᴴ * E.lift i = 1 := by
  rw [lift,Matrix.conjTranspose_smul,star_star,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    E.costar,one_smul,T.unit]

omit [Nonempty X] in
theorem product (i j : H) : E.lift i * E.lift j = E.lift (i+j) := by
  obtain ⟨c,_,he⟩ := T.closed i j
  have hc : E.c i * E.c j = c * E.c (i+j) := by
    apply smul_left_injective ℂ E.nz
    have hf := congrArg (fun A : Op X => A *ᵥ E.v) he
    rw [← Matrix.mulVec_mulVec,E.eig,Matrix.mulVec_smul,E.eig,smul_smul,mul_comm (E.c j),
      Matrix.smul_mulVec] at hf
    change _ = c • (T.U (i+j : H) *ᵥ E.v) at hf
    rw [E.eig,smul_smul] at hf
    exact hf
  apply smul_right_injective (Op X) (mul_ne_zero (E.nonzero i) (E.nonzero j))
  dsimp only
  rw [← smul_smul,← Matrix.mul_smul,← Matrix.smul_mul,E.normalized,E.normalized,
    he,hc,← smul_smul,E.normalized]
  rfl


omit [Nonempty X] in
include E in
theorem normalizable : ∃ F : T.Eigen H, star F.v ⬝ᵥ F.v = 1 := by
  let c := star E.v ⬝ᵥ E.v
  have hc : c ≠ 0 := dotProduct_star_self_eq_zero.not.mpr E.nz
  obtain ⟨hre,him⟩ := Complex.nonneg_iff.mp (dotProduct_star_self_nonneg E.v)
  let r := Real.sqrt c.re
  have hs : (r : ℂ) ^ 2 = c := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt hre]
    exact Complex.ext rfl him
  have hr : (r : ℂ) ≠ 0 := fun h => hc (by rw [← hs,h,zero_pow (by decide)])
  refine ⟨⟨(r : ℂ)⁻¹ • E.v,E.c,smul_ne_zero (inv_ne_zero hr) E.nz,?_⟩,?_⟩
  · intro i
    rw [Matrix.mulVec_smul,E.eig,smul_comm]
  · dsimp only
    rw [star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,
      Complex.star_def,map_inv₀,Complex.conj_ofReal,← pow_two,inv_pow,hs]
    exact inv_mul_cancel₀ hc

end Eigen
end Projective

end Holant.Pauli

