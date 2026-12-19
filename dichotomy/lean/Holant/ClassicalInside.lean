import Holant.ClassicalRestriction

/-!
# Matched cuts inside isometric inclusions

Both the state and its sector register restrict to the occupied
subspaces. The register is still represented by its orthogonal
projections on the original physical position.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker

namespace Inside

open MatchedSpace

variable {X Y Z K : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K]
  [DecidableEq Z] [DecidableEq K]
  {U : Matrix X Z ℂ} {V : Matrix Y K ℂ} {R : Op (Z × K)}

omit [Fintype Y] in
theorem right_expand (hu : Uᴴ * U = 1) (V : Matrix Y K ℂ) (R : Op (Z × K)) :
    right (expand (U ⊗ₖ V) R) = expand V (right R) := by
  have pair (p q : Z × K) (z : ℂ) :
      Matrix.single p q z = Matrix.single p.1 q.1 z ⊗ₖ Matrix.single p.2 q.2 1 := by
    rw [Matrix.single_kronecker_single,mul_one]
  rw [Matrix.matrix_eq_sum_single R]
  simp only [expand_sum,right_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [pair,expand_pair,right_tensor,right_tensor,expand_trace hu,expand_scalar]

omit [Fintype Y] [Fintype K] [DecidableEq K] in
theorem supported (hu : Uᴴ * U = 1) (D : Op Z) :
    U * Uᴴ * expand U D = expand U D := by
  rw [expand,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc U Uᴴ U,hu,Matrix.mul_one]

variable (M : Blocks X Y)

theorem left_restriction (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (he : M.rho = expand (U ⊗ₖ V) R) : M.L.IsometricOn Uᴴ := by
  apply M.L.isometricOn_of_diagonal M.leftWeight_ne
  rw [Matrix.conjTranspose_conjTranspose,← M.left_rho,he,left_expand _ hv,supported hu]

theorem right_restriction (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (he : M.rho = expand (U ⊗ₖ V) R) : M.R.bar.IsometricOn Vᵀ := by
  have hm : M.R.IsometricOn Vᴴ := by
    apply M.R.isometricOn_of_diagonal (w := M.rightWeight)
    · exact fun _ => mul_ne_zero (mul_ne_zero (mass_ne M.p _) (mass_ne (M.eta _) _))
        (mass_ne (M.theta _) _)
    rw [Matrix.conjTranspose_conjTranspose,← M.right_rho,he,right_expand hu,supported hv]
  intro i j
  have hh := congrArg Matrix.conjTranspose (hm i j)
  rw [Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_mul,Frame.unit_star,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at hh
  have ht : (Vᵀ)ᴴ = (Vᴴ)ᵀ := by ext; rfl
  rw [Frame.bar_unit,ht,← Matrix.transpose_mul,← Matrix.transpose_mul,hh]

omit [Fintype K] [DecidableEq K] [DecidableEq Z] in
theorem recover_blocks (ha : M.L.IsometricOn Uᴴ) (i : Fin M.n) :
    expand U (expand Uᴴ (block M i)) = block M i := by
  rw [expand_comp]
  have hj (s : M.AB) : expand (U * Uᴴ) (M.L.unit s s) = M.L.unit s s := by
    have he := ha s s
    rw [Matrix.conjTranspose_conjTranspose] at he
    have hh := congrArg Matrix.conjTranspose he
    rw [Matrix.conjTranspose_mul,Frame.unit_star] at hh
    rw [expand,he,hh]
  simp only [block,Frame.diagonal,expand_sum,expand_scalar,hj]

theorem restricted (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (he : M.rho = expand (U ⊗ₖ V) R) :
    ∃ N : Blocks Z K, N.rho = R ∧
      expand (U ⊗ₖ U) (Register.control (block N) (block N)) =
        Register.control (block M) (block M) := by
  have ha := left_restriction M hu hv he
  have hb := right_restriction M hu hv he
  let N := M.relocate Uᴴ Vᵀ ha hb
  have hi : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,hu,hv,Matrix.one_kronecker_one]
  have hn : N.rho = R := by
    have h : expand (U ⊗ₖ V)ᴴ M.rho = R := by rw [he,expand_pull hi]
    have ht : ((Vᵀ)ᴴ)ᵀ = Vᴴ := by ext; rfl
    rw [Matrix.conjTranspose_kronecker,← ht,Blocks.rho,expand_choi] at h
    unfold N
    rw [Blocks.rho,M.kraus_relocate,h]
  refine ⟨N,hn,?_⟩
  rw [← control_expand]
  have hp : (fun i => expand U (block N i)) = block M := by
    funext i
    unfold N
    rw [block_relocated,recover_blocks M ha]
  rw [hp]

open Cook.Directed

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {A : Bundle C} {S : Set (Gate A D)}
  {P : Placement C D X} {Q : Placement C D Y}

theorem controlled_corner (H : Physical S) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (hr : R.PosSemidef) (ht : trace R = 1)
    (hg : (P.pair Q).Allows S (Channel.expand (U ⊗ₖ V) R)) :
    ∃ N : Blocks Z K, N.rho = R ∧
      (P.pair P).Allows S
        (Channel.expand (U ⊗ₖ U) (Register.control (block N) (block N))) := by
  classical
  have hi : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,hu,hv,Matrix.one_kronecker_one]
  have ht' := (expand_trace hi R).trans ht
  have hl : Channel.expand (U ⊗ₖ V) R ≠ 0 := by
    intro hz
    rw [hz,Matrix.trace_zero] at ht'
    exact zero_ne_one ht'
  obtain ⟨c,_,W,hw⟩ := H.positive _ _ hg (expand_pos _ hr) hl
  have hc := congrArg trace hw
  rw [W.rho_trace,Matrix.trace_smul,ht',smul_eq_mul,mul_one] at hc
  rw [← hc,one_smul] at hw
  obtain ⟨M,he,hg'⟩ := controlled H.adjoint hg ⟨W,hw⟩
  obtain ⟨N,hn,hp⟩ := restricted M hu hv he
  exact ⟨N,hn,hp.symm ▸ hg'⟩

end Inside

end Holant.Pauli

