import Holant.Regular
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Polynomial rank bounds and restriction to exact ranks in a Zariski hull. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Interpolation

open Matrix

variable {I X : Type} [Fintype X] [DecidableEq X]

private theorem rank_minor_exists (M : Matrix X X ℂ) {n : ℕ} (h : n ≤ M.rank) :
    ∃ (P Q : Matrix X X ℂ) (f : Fin n → X), ((P * M * Q).submatrix f f).det ≠ 0 := by
  obtain ⟨P, Q, e, _, _, he⟩ := M.exists_rank_normal_form
  let f (j : Fin n) := e.symm (.inl (Fin.castLE h j))
  refine ⟨P, Q, f, ?_⟩
  have h₁ : (P * M * Q).submatrix f f = 1 := by
    ext i j
    simp [f, he, Matrix.one_apply]
  rw [h₁, Matrix.det_one]
  exact one_ne_zero

omit [DecidableEq X] in
private theorem rank_minor_bound (M P Q : Matrix X X ℂ) {n : ℕ} (f : Fin n → X)
    (h : ((P * M * Q).submatrix f f).det ≠ 0) : n ≤ M.rank := by
  have h₁ := (Matrix.rank_submatrix_le (P * M * Q) f f).trans
    ((Matrix.rank_mul_le_left (P * M) Q).trans (Matrix.rank_mul_le_right P M))
  simpa only [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] using h₁

variable {M : (I → ℂ) → Matrix X X ℂ}

omit [DecidableEq X] in
private theorem regular_rank_minor (hM : ∀ i j, Regular (fun x => M x i j))
    (P Q : Matrix X X ℂ) {n : ℕ} (f : Fin n → X) :
    Regular (fun x => ((P * M x * Q).submatrix f f).det) := by
  apply Regular.det
  intro i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact Regular.sum fun k => (Regular.sum fun l => (Regular.const _).mul (hM l k)).mul
    (Regular.const _)

/-- A polynomial family preserves any common upper bound on ranks when
passing to the complex Zariski closure. -/
theorem rank_le_of_mem_hull (hM : ∀ i j, Regular (fun x => M x i j))
    {S : Set (I → ℂ)} {v : I → ℂ} (hv : v ∈ hull S) {n : ℕ}
    (hs : ∀ x ∈ S, (M x).rank ≤ n) : (M v).rank ≤ n := by
  by_contra! hn
  obtain ⟨P, Q, f, hf⟩ := rank_minor_exists (M v) hn
  refine hf ((regular_rank_minor hM P Q f).transfer hv fun x hx => ?_)
  by_contra hm
  exact (Nat.not_succ_le_self n) ((rank_minor_bound (M x) P Q f hm).trans (hs x hx))

theorem rank_sublevel_hull (hM : ∀ i j, Regular (fun x => M x i j)) (n : ℕ) :
    hull {v | (M v).rank ≤ n} = {v | (M v).rank ≤ n} := by
  apply Set.Subset.antisymm
  · intro v hv
    exact rank_le_of_mem_hull hM hv (fun _ hx => hx)
  · exact subset_hull _

/-- On a rank-bounded family, points of maximal rank in the hull already
belong to the hull of the exact-rank stratum. -/
theorem mem_hull_exact_rank (hM : ∀ i j, Regular (fun x => M x i j))
    {S : Set (I → ℂ)} {v : I → ℂ} (hv : v ∈ hull S) {n : ℕ}
    (hs : ∀ x ∈ S, (M x).rank ≤ n) (hn : (M v).rank = n) :
    v ∈ hull {x | x ∈ S ∧ (M x).rank = n} := by
  obtain ⟨P, Q, f, hf⟩ := rank_minor_exists (M v) (Nat.le_of_eq hn.symm)
  apply hull_mono _ (hull_restrict (regular_rank_minor hM P Q f) hv hf)
  rintro x ⟨hx, hminor⟩
  exact ⟨hx, le_antisymm (hs x hx) (rank_minor_bound (M x) P Q f hminor)⟩

private theorem map_mem_hull (σ : ℂ ≃+* ℂ) {S : Set (I → ℂ)} {x : I → ℂ} (hx : x ∈ hull S) :
    σ ∘ x ∈ hull ((fun v => σ ∘ v) '' S) := by
  intro P hP
  have h (v : I → ℂ) :
      σ.symm (MvPolynomial.eval (σ ∘ v) P) = MvPolynomial.eval v (MvPolynomial.map σ.symm.toRingHom P) := by
    have he : σ.symm.toRingHom ∘ (σ ∘ v) = v := by
      funext i
      exact σ.symm_apply_apply (v i)
    exact (MvPolynomial.map_eval σ.symm.toRingHom (σ ∘ v) P).trans
      (congrArg (fun a => MvPolynomial.eval a (MvPolynomial.map σ.symm.toRingHom P)) he)
  apply σ.symm.injective
  rw [map_zero, h]
  apply hx
  intro v hv
  rw [← h, hP _ ⟨v, hv, rfl⟩, map_zero]

/-- Field automorphisms preserve the complex Zariski hull, even though they
need not preserve convergence in the ordinary topology. -/
theorem hull_map_equiv (σ : ℂ ≃+* ℂ) (S : Set (I → ℂ)) :
    hull ((fun v => σ ∘ v) '' S) = (fun v => σ ∘ v) '' hull S := by
  have he (x : I → ℂ) : σ ∘ (σ.symm ∘ x) = x := by
    funext i
    exact σ.apply_symm_apply (x i)
  have he' (x : I → ℂ) : σ.symm ∘ (σ ∘ x) = x := by
    funext i
    exact σ.symm_apply_apply (x i)
  apply Set.Subset.antisymm
  · intro x hx
    refine ⟨σ.symm ∘ x, ?_, he x⟩
    have hsub : ((fun v => σ.symm ∘ v) '' ((fun v => σ ∘ v) '' S)) ⊆ S := by
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      simpa only [he'] using hv
    exact hull_mono hsub (map_mem_hull σ.symm hx)
  · rintro _ ⟨x, hx, rfl⟩
    exact map_mem_hull σ hx

private theorem rank_le_map_equiv (σ : ℂ ≃+* ℂ) (M : Matrix X X ℂ) :
    M.rank ≤ (M.map σ).rank := by
  obtain ⟨P, Q, f, hf⟩ := rank_minor_exists M le_rfl
  apply rank_minor_bound (M.map σ) (P.map σ) (Q.map σ) f
  have h : (P.map σ * M.map σ * Q.map σ).submatrix f f =
      ((P * M * Q).submatrix f f).map σ := by
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    rfl
  rw [h]
  change (σ.mapMatrix ((P * M * Q).submatrix f f)).det ≠ 0
  rw [← σ.map_det]
  exact fun hz => hf (σ.injective (hz.trans (map_zero σ).symm))

/-- Rank is invariant under entrywise application of a field automorphism. -/
theorem matrix_rank_map_equiv (σ : ℂ ≃+* ℂ) (M : Matrix X X ℂ) : (M.map σ).rank = M.rank := by
  apply le_antisymm _ (rank_le_map_equiv σ M)
  have h := rank_le_map_equiv σ.symm (M.map σ)
  have he : (M.map σ).map σ.symm = M := by
    ext i j
    exact σ.symm_apply_apply (M i j)
  rwa [he] at h

end Holant.Interpolation
