import Holant.ClassicalMassList

/-!
# Spectral bounds for a position inside a product

Orthogonal embedding preserves nonzero spectra. Marginalizing a
product adds at most one spectral entry for each joint eigenvector.
The bound uses no diagonalizing coordinates of the residue model.
-/

set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Mass

open Conditional Change Filtration.Spectra Gauge Corners

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {U : Matrix X Y ℂ} {A : Op Y} {L : Set ℂ} {n : ℕ}

theorem embedding (hu : Uᴴ * U = 1) (ha : A.PosSemidef) :
    In L (expand U A) ↔ In L A := by
  obtain ⟨F,w,rfl⟩ := HasFrame ha
  have h : F.IsometricOn U := by intro i j; rw [hu,Matrix.one_mul]
  have hh : expand U (F.diagonal w) = (F.transport U h).diagonal w := by
    simp only [Frame.diagonal,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,Frame.transport,Frame.unit,expand,
      Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.star_mulVec]
  rw [hh]
  have hs {Z : Type} [Fintype Z] [DecidableEq Z] (G : Frame Z Y) (K : Set ℂ)
      (hk : In K (G.diagonal w)) {Y' : Type} [Fintype Y'] [DecidableEq Y'] (V : Frame Y' Y) :
      In K (V.diagonal w) := by
    intro z hz hn
    obtain ⟨i,rfl⟩ := spectrum_sum (V.diagonal w) (fun i => w i • V.unit i i) w rfl
      (fun i => by rw [Matrix.mul_smul,V.diagonal_mul]) hz hn
    exact hk _ (Filtration.ReplayOp.frame_spectrum G _ i) hn
  exact ⟨fun h => hs _ _ h _,fun h => hs _ _ h _⟩

variable {I : Type} [Fintype I] [DecidableEq I] {T : I → Type}
  [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)] [∀ i, DecidableEq (T i)]
  {M : ∀ i, Op (T i)} {z : ℂ}

omit [∀ i, Nonempty (T i)] [∀ i, DecidableEq (T i)] in
theorem trace_product (M : ∀ i, Op (T i)) : trace (kron M) = ∏ i, trace (M i) := by
  simp only [Matrix.trace,kron,Matrix.diag_apply,Matrix.of_apply,Fintype.prod_sum]

theorem factor_spectrum (hm : ∀ i, (M i).PosSemidef) (h : In L (z • kron M))
    (i : I) (hc : Fintype.card (Slice T (Other i)) ≤ n) :
    In (base n L) ((z * trace (restMap M i)) • M i) := by
  let U := fun i => (hm i).isHermitian.eigenvectorUnitary
  let p : ∀ i, T i → ℂ := fun i j => (hm i).isHermitian.eigenvalues j
  have hp (i : I) : rotateDiagonal (U i) (p i) = M i :=
    (hm i).isHermitian.spectral_theorem.symm
  let w : Config T → ℂ := fun x => z * ∏ i, p i (x i)
  have he : (Frame.columns (Filtration.Positive.productRot U)).diagonal w = z • kron M := by
    change (Frame.columns (Filtration.Positive.productRot U)).diagonal
      (z • (fun x : Config T => ∏ i, p i (x i))) = _
    rw [Frame.columns_diagonal,rotateDiagonal_smul,Filtration.Positive.kron_rotated]
    simp only [hp]
  rw [← he] at h
  have ht (j : I) : trace (M j) = ∑ u, p j u := by
    rw [← hp j,← Frame.columns_diagonal,Frame.diagonal_trace]
  have hj : (z * trace (restMap M i)) • M i =
      (Frame.columns (U i)).diagonal (fun x => z * trace (restMap M i) * p i x) := by
    rw [← hp i]
    simp only [← Frame.columns_diagonal,Frame.diagonal,Finset.smul_sum,smul_smul]
  rw [hj]
  apply in_frame
  intro x
  have hx : z * trace (restMap M i) * p i x =
      ∑ y : Slice T (Other i), w ((readOne T i).symm (x,y)) := by
    have hs (y : Slice T (Other i)) :
        w ((readOne T i).symm (x,y)) = z * (p i x * ∏ k : Other i, p k (y k)) := by
      let u := (readOne T i).symm (x,y)
      have hu : readOne T i u = (x,y) := Equiv.apply_symm_apply _ _
      have hx' : u i = x := congrArg Prod.fst hu
      have hy' (k : Other i) : u k = y k := congrFun (congrArg Prod.snd hu) k
      change z * ∏ j, p j (u j) = _
      rw [← Finset.prod_mul_prod_compl {i},Finset.prod_singleton,hx']
      have hk : (∏ k ∈ ({i}ᶜ : Finset I), p k (u k)) = ∏ k : Other i, p k (y k) := by
        simp only [← hy']
        exact (Finset.prod_coe_sort (Other i) (fun k => p k (u k))).symm
      rw [hk]
    simp only [hs,← Finset.mul_sum,restMap,trace_product,ht,Fintype.prod_sum]
    ring
  rw [hx]
  exact sum_mem (fun _ => entries _ h _) hc

end Mass

end Holant.Pauli

