import Holant.ClassicalTensorRange
import Holant.ClassicalExtreme

/-!
# The two extremal factorizations

For each label the size of the shared matrix algebra is constant
across all live branches. The cases of a one-dimensional algebra and
a one-dimensional spectator both force terminality.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel ClassicalSum
open scoped MatrixOrder ComplexOrder Kronecker

namespace Center

open MatchedSpace

variable {X Y Z L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L]
  (M : Blocks X Y) (j : Fin M.n)
  {V : Matrix Z (M.A j × M.B j) ℂ}

theorem singleton_formula (ha : Subsingleton (M.A j)) (hv : Vᴴ * V = 1)
    (D : Op Z) (hd : D ∈ LinearMap.range (tensorMap V (beta M j))) :
    D = trace D • tensorMap V (beta M j) 1 := by
  obtain ⟨A,rfl⟩ := hd
  obtain ⟨a⟩ := amplitude_nonempty (M.eta j)
  have ht : trace (tensorMap V (beta M j) A) = A a a := by
    rw [tensorMap_apply,expand_trace hv,Matrix.trace_kronecker,beta,Matrix.trace_diagonal,
      Amplitudes.total,mul_one,Matrix.trace,single_sum ha a,Matrix.diag_apply]
  have he : A = A a a • (1 : Op (M.A j)) := by
    ext d e
    rw [ha.elim d a,ha.elim e a,Matrix.smul_apply,Matrix.one_apply,ite_eq_left rfl,
      smul_eq_mul,mul_one]
  rw [ht,← map_smul]
  exact congrArg _ he

theorem scalar_case (R : Op (Z × L)) (hm : Matched R) (ha : Subsingleton (M.A j))
    (hv : Vᴴ * V = 1) (hs : slices R = LinearMap.range (tensorMap V (beta M j))) :
    Terminal R := by
  classical
  obtain ⟨T,rfl⟩ := hm
  have hm := slices_mem T.rho 1
  rw [Change.contraction_id,hs] at hm
  have he := singleton_formula M j ha hv _ hm
  rw [left_trace,T.rho_trace,one_smul] at he
  refine scalar_terminal T fun D hd => ?_
  rw [he]
  exact singleton_formula M j ha hv D (hs ▸ hd)

theorem full_case [DecidableEq Z] (R : Op (Z × L)) (hm : Matched R)
    (hb : Subsingleton (M.B j)) (hv : V * Vᴴ = 1)
    (hs : slices R = LinearMap.range (tensorMap V (beta M j))) :
    Terminal R := by
  obtain ⟨T,rfl⟩ := hm
  obtain ⟨b⟩ := amplitude_nonempty (M.beta j)
  apply onto_terminal
  intro D
  rw [hs]
  let B := expand Vᴴ D
  let A := Matrix.of fun (x y : M.A j) => B (x,b) (y,b)
  have he : A ⊗ₖ beta M j = B := by
    ext ⟨x,u⟩ ⟨y,v⟩
    rw [hb.elim u b,hb.elim v b,Matrix.kronecker_apply,beta,Matrix.diagonal_apply_eq,
      single_mass _ hb b,mul_one]
    rfl
  refine ⟨A,?_⟩
  rw [tensorMap_apply,he,expand_comp,hv,expand,Matrix.one_mul,
    Matrix.conjTranspose_one,Matrix.mul_one]

end Center

end Holant.Pauli

