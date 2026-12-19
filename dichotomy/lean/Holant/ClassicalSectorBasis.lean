import Holant.ClassicalSectorPower

/-!
# Reading arbitrary active projection families

An orthonormal frame on each nonzero sector gives a single rectangular
isometry indexed by the union of the frames. In this isometry each
projector is an indicator diagonal regardless of its multiplicity.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker

namespace Conditional

variable {A I : Type} [Fintype A] {E : I → Op A}

theorem projection_frame [DecidableEq A] {P : Op A}
    (hp : P.PosSemidef) (hs : P * P = P) (hn : P ≠ 0) :
    ∃ (n : ℕ) (U : Matrix A (Fin n) ℂ), Uᴴ * U = 1 ∧ U * Uᴴ = P ∧ 0 < n := by
  have ht := lt_of_le_of_ne hp.trace_nonneg (Ne.symm (mt hp.trace_eq_zero_iff.mp hn))
  have ht' : trace ((trace P)⁻¹ • P) = 1 := by
    rw [Matrix.trace_smul,smul_eq_mul,inv_mul_cancel₀ ht.ne']
  obtain ⟨n,W,p,hw⟩ := Frame.spectral_frame (hp.smul (inv_pos.mpr ht).le) ht'
  have hx : W.IsometricOn P :=
    W.isometricOn_of_diagonal p.mass_ne_zero (by rw [hp.isHermitian.eq,hs,hw,Matrix.mul_smul,hs])
  have h1 : P * (W.columnsMatrix * W.columnsMatrixᴴ) = W.columnsMatrix * W.columnsMatrixᴴ := by
    rw [W.projector,Frame.diagonal,Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := hx i i
    rw [hp.isHermitian.eq,hs] at hi
    rw [Matrix.mul_smul,hi]
  have h2 := W.projection_fixes p.mass
  rw [hw,Matrix.mul_smul] at h2
  have h3 := congrArg Matrix.conjTranspose (smul_right_injective _ (inv_ne_zero ht.ne') h2)
  rw [Matrix.conjTranspose_mul,hp.isHermitian.eq,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,h1] at h3
  obtain ⟨i⟩ := amplitude_nonempty p
  exact ⟨n,W.columnsMatrix,W.isometry,h3,i.pos⟩

structure Basis (E : I → Op A) where
  n : I → ℕ
  inc : ∀ i, Matrix A (Fin (n i)) ℂ
  iso : ∀ i, (inc i)ᴴ * inc i = 1
  proj : ∀ i, inc i * (inc i)ᴴ = E i
  live : ∀ i, 0 < n i

def Sectors.basis [DecidableEq A] (h : Sectors E) : Basis E := by
  choose n U hu he hn using fun i => projection_frame (h.positive i) (h.idem i) (h.live i)
  exact ⟨n,U,hu,he,hn⟩

namespace Basis

variable (M : Basis E)

abbrev Index := (Σ i, Fin (M.n i))

def U : Matrix A M.Index ℂ := Matrix.of fun x p => M.inc p.1 x p.2

theorem left (i : I) : E i * M.inc i = M.inc i := by
  rw [← M.proj,Matrix.mul_assoc,M.iso,Matrix.mul_one]

theorem right (i : I) : (M.inc i)ᴴ * E i = (M.inc i)ᴴ := by
  rw [← M.proj,← Matrix.mul_assoc,M.iso,Matrix.one_mul]

theorem isometry [DecidableEq I] (h : Sectors E) : M.Uᴴ * M.U = 1 := by
  ext ⟨i,u⟩ ⟨j,v⟩
  change ((M.inc i)ᴴ * M.inc j) u v = _
  by_cases he : i = j
  · subst j
    rw [M.iso]
    simp [Matrix.one_apply]
  rw [← M.right i,← M.left j,Matrix.mul_assoc,← Matrix.mul_assoc (E i),
    h.orth _ _ he,Matrix.zero_mul,Matrix.mul_zero]
  simp [he]

variable [Fintype I] [DecidableEq I]

def shade (i : I) : Op M.Index := Matrix.diagonal (fun p => if p.1 = i then 1 else 0)

theorem indicator (i : I) : expand M.U (M.shade i) = E i := by
  ext a b
  rw [← M.proj i,expand,Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_sigma]
  simp [shade,Matrix.mul_diagonal,U]

def read : Reader M.shade M.Index where
  U := 1
  isometry := by rw [Matrix.conjTranspose_one,Matrix.mul_one]
  label := Sigma.fst
  onto := fun i => ⟨⟨i,⟨0,M.live i⟩⟩,rfl⟩
  read i := by rw [expand,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]; rfl

end Basis

end Conditional

end Holant.Pauli

