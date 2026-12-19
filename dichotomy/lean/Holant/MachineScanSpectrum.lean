import Holant.MachineScanImages
import Holant.ChannelFlagScanSpectrum
import Holant.ResidueIdempotent

/-!
# Range certificates for specialized physical flattenings

The dual matrix need not be the adjoint of the primal in the
valuation ring. Only the product is identified with the positive
marginal. The polynomial inverse on its support supplies a right
factor witnessing the range in the residue field.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Holant.Oracle.Chart.Images
open Matrix Channel Pauli Channel.Filtration Channel.Filtration.ReplayOp Descent
open scoped Classical MatrixOrder ComplexOrder

variable {A B L : Type} [Field L] [Fintype A] [DecidableEq A] [Fintype B]
    {v : Place L} {D P : Matrix A A ℂ}

theorem inverse (h : D.PosSemidef) (s : Replay.regular (Good v) D) (p : SupportOf D P)
    (M : Matrix A A v.A) (e : v.A.subtype.mapMatrix M = D) :
    ∃ T : Matrix A A v.A, D * v.A.subtype.mapMatrix T = P := by
  let V : View L A := ⟨1,fun _ => 0⟩
  have a : At v V D := ⟨M,e,stable.mpr (fun _ _ _ => le_rfl)⟩
  let U := h.isHermitian.eigenvectorUnitary
  let y := fun i => (h.isHermitian.eigenvalues i : ℂ)
  let F := Frame.columns U
  have he : F.diagonal y = D :=
    (Frame.columns_diagonal U y).trans h.isHermitian.spectral_theorem.symm
  have hp (i : A) (hi : y i ≠ 0) : Good v (y i) :=
    s _ (he ▸ frame_spectrum F y i) hi
  obtain ⟨T,ht,_⟩ := (frame_rule F).invert (he.symm ▸ a : At v V (F.diagonal y)) hp
  have hu : y * y⁻¹ = mask y := funext fun i => by
    by_cases z : y i = 0 <;> simp [mask,z]
  refine ⟨T,?_⟩
  rw [ht,p.eq_powerAt h,powerAt]
  have hq : mask y = fun i => if h.isHermitian.eigenvalues i = 0 then (0 : ℂ)
      else (h.isHermitian.eigenvalues i ^ (0:ℝ) : ℝ) := by
    funext i
    simp [mask,y]
  rw [← hq,← Frame.columns_diagonal,← hu]
  exact (congrArg (· * F.diagonal y⁻¹) he.symm).trans (((frame_rule F).2 y y⁻¹).1.symm)

omit [DecidableEq A] [Fintype A] [Fintype B] in
theorem same {O : Type} [CommRing O] (φ : O →+* ℂ) (hi : Function.Injective φ)
    {M N : Matrix A B O} (e : M.map φ = N.map φ) : M = N :=
  Matrix.ext fun i j => hi (congrArg (fun U : Matrix A B ℂ => U i j) e)

theorem Range.specialize {F : Matrix A B v.A} {G : Matrix B A v.A}
    {M : Matrix A B ℂ} {c : ℂ} (hf : F.map v.A.subtype = c • M)
    (h : v.A.subtype.mapMatrix (F * G) = M * Mᴴ)
    (s : Replay.regular (Good v) (M * Mᴴ)) {U : Matrix A A v.A}
    (p : SupportOf (M * Mᴴ) (v.A.subtype.mapMatrix U)) :
    Range (F.map v.reduce) (v.reduce.mapMatrix U) := by
  have a : U * F = F := by
    apply same v.A.subtype Subtype.val_injective
    rw [Matrix.map_mul,hf,Matrix.mul_smul]
    have l : (v.A.subtype.mapMatrix U) * M = M := by
      have e : (v.A.subtype.mapMatrix U - 1) * (M * Mᴴ) = 0 := by
        rw [Matrix.sub_mul,p.fixed,Matrix.one_mul,sub_self]
      rwa [Matrix.mul_self_mul_conjTranspose_eq_zero,Matrix.sub_mul,
        Matrix.one_mul,sub_eq_zero] at e
    exact congrArg (c • ·) l
  have pos : (M * Mᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _
  obtain ⟨T,ht⟩ := inverse pos s p _ h
  have l : F * (G * T) = U := by
    apply same v.A.subtype Subtype.val_injective
    rw [← Matrix.mul_assoc,Matrix.map_mul]
    rw [← h] at ht
    exact ht
  refine ⟨?_,(G * T).map v.reduce,?_⟩
  · change U.map v.reduce * F.map v.reduce = _
    rw [← Matrix.map_mul,a]
  rw [← Matrix.map_mul,l]
  rfl

omit [DecidableEq A] in
theorem Range.rank_eq {K : Type} [Field K] {F : Matrix A B K} {U : Matrix A A K}
    (h : Range F U) : F.rank = U.rank := by
  obtain ⟨V,hV⟩ := h.spans
  refine le_antisymm ?_ ?_
  · simpa only [h.acts] using Matrix.rank_mul_le_left U F
  · simpa only [hV] using Matrix.rank_mul_le_left F V

/-- A branch with a certified integral marginal support has exactly its
original rank after specialization to a sufficiently large characteristic. -/
theorem Range.specialize_rank {p : ℕ} [CharP L p] (hp : Fintype.card A < p)
    {F : Matrix A B v.A} {G : Matrix B A v.A}
    {M : Matrix A B ℂ} {c : ℂ} (hf : F.map v.A.subtype = c • M)
    (h : v.A.subtype.mapMatrix (F * G) = M * Mᴴ)
    (s : Replay.regular (Good v) (M * Mᴴ)) {U : Matrix A A v.A}
    (q : SupportOf (M * Mᴴ) (v.A.subtype.mapMatrix U)) :
    (F.map v.reduce).rank = M.rank := by
  obtain ⟨T,hT⟩ := inverse (Matrix.posSemidef_self_mul_conjTranspose M) s q _ h
  have r : Range (M * Mᴴ) (U.map v.A.subtype) := ⟨q.fixed,T.map v.A.subtype,hT⟩
  calc
    (F.map v.reduce).rank = (U.map v.reduce).rank := (Range.specialize hf h s q).rank_eq
    _ = (U.map v.A.subtype).rank :=
      idempotent_rank_specializes hp v.A.subtype v.reduce Subtype.val_injective U r.idem
    _ = (M * Mᴴ).rank := r.rank_eq.symm
    _ = M.rank := Matrix.rank_self_mul_conjTranspose _

end Holant.Oracle.Chart.Images
