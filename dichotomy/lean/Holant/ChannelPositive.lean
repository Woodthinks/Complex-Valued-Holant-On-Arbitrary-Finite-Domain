import Holant.ChannelPieces

/-!
# Positive transfer matrices

A Hermitian sequence with positive definite limit is eventually positive
definite. For a positive transfer matrix, a product Gram factorization
forces a product transfer by uniqueness of the positive square root.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


open Gauge Filter Topology
open scoped Kronecker

variable [DecidableEq X]

theorem eventual_posDef {A : ℕ → Op X} {B : Op X} (ha : Tendsto A atTop (𝓝 B))
    (hh : ∀ n, (A n).IsHermitian) (hp : B.PosDef) : ∀ᶠ n in atTop, (A n).PosDef := by
  by_contra hn
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  let U (n : ℕ) := star (hh (φ n)).eigenvectorUnitary
  let p (n : ℕ) (i : X) : ℂ := (hh (φ n)).eigenvalues i
  have hu (n : ℕ) : sand (U n).val (A (φ n)) = diagonal (p n) := by
    have h := (hh (φ n)).conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  let : FirstCountableTopology (Rot X) :=
    (show Topology.IsInducing (Y := X → X → ℂ) (fun a : Rot X => fun i j => a.val i j)
      from ⟨rfl⟩).firstCountableTopology
  let : CompactSpace (Rot X) := compact_rot
  obtain ⟨V,ψ,hψ,hv⟩ := CompactSpace.tendsto_subseq U
  have hc := ha.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
  obtain ⟨q,hq,ht⟩ := diagonal_tendsto (p := p ∘ ψ) hv hc (fun n => hu (ψ n))
  have hd : (diagonal q).PosDef := by
    rw [← hq]
    exact (Matrix.IsUnit.posDef_star_right_conjugate_iff (show IsUnit V.val from Unitary.isUnit_coe)).mpr hp
  have hh' : ∀ᶠ n in atTop, ∀ i, 0 < (p (ψ n) i).re := by
    apply eventually_all.mpr
    intro i
    have ht' := (Complex.continuous_re.tendsto _).comp (tendsto_pi_nhds.mp ht i)
    exact ht'.eventually (lt_mem_nhds (Complex.pos_iff.mp
      (Matrix.posDef_diagonal_iff.mp hd i)).1)
  obtain ⟨n,hn⟩ := hh'.exists
  exact hbad (ψ n) ((hh _).posDef_iff_eigenvalues_pos.mpr hn)

def ProductOperator (T : Op (X × Y)) : Prop := ∃ P : Op X, ∃ Q : Op Y, T = P ⊗ₖ Q

omit [DecidableEq X] in
theorem ProductOperator.positive_factors {T : Op (X × Y)}
    (h : ProductOperator T) (ht : T.PosSemidef) :
    ∃ (P : Op X) (Q : Op Y), P.PosSemidef ∧ Q.PosSemidef ∧ T = P ⊗ₖ Q := by
  by_cases hz : trace T = 0
  · exact ⟨0,0,Matrix.PosSemidef.zero,Matrix.PosSemidef.zero,
      by rw [ht.trace_eq_zero_iff.mp hz]; simp⟩
  refine ⟨left T, (trace T)⁻¹ • right T, left_pos ht,
    (right_pos ht).smul (inv_nonneg.mpr ht.trace_nonneg),?_⟩
  obtain ⟨P,Q,rfl⟩ := h
  rw [left_tensor,right_tensor, Matrix.kronecker_smul,Matrix.smul_kronecker,
    Matrix.kronecker_smul,smul_smul (trace Q),mul_comm (trace Q),← Matrix.trace_kronecker,
    inv_smul_smul₀ hz]

variable [DecidableEq Y]

theorem root_product {T : Op (X × Y)} (ht : T.PosSemidef) (h : ProductOperator T) :
    ProductOperator (root T) := by
  obtain ⟨P,Q,hp,hq,rfl⟩ := h.positive_factors ht
  refine ⟨root P, root Q, ?_⟩
  apply (CFC.sqrt_eq_iff _ _ ht.nonneg ((root_psd P).kronecker (root_psd Q)).nonneg).mpr
  rw [← Matrix.mul_kronecker_mul, root_sq hp, root_sq hq]

theorem product_of_product_gram {T : Op (X × Y)} (ht : T.PosSemidef)
    (hg : ProductOperator (Tᴴ * T)) : ProductOperator T := by
  have hr := root_product (Matrix.posSemidef_conjTranspose_mul_self T) hg
  have he : root (Tᴴ * T) = T :=
    (CFC.sqrt_eq_iff _ _ (Matrix.posSemidef_conjTranspose_mul_self T).nonneg ht.nonneg).mpr
      (by rw [ht.isHermitian.eq])
  rwa [he] at hr

end Holant.Channel