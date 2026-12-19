import Holant.ClassicalCore

/-!
# Dual supports on an edge

The support basis at one end is conjugated and relabelled at the
other. Balance is only used to transport the support and its dimension,
so the proportionality constant never enters the network value.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder

namespace Sites

variable {C D V X Y Z : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {A : Bundle C} {S : Set (Gate A D)}
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {p : Σ v, I v}

def reverse (e : X ≃ Y) (M : Matrix X Z ℂ) : Matrix Y Z ℂ :=
  Mᴴᵀ.submatrix e.symm (Equiv.refl Z)

theorem reverse_entry (e : X ≃ Y) (M : Matrix X Z ℂ) (x : X) (z : Z) :
    reverse e M (e x) z = star (M x z) := by
  simp [reverse]

theorem reverse_iso [Fintype X] [Fintype Y] [DecidableEq Z]
    (e : X ≃ Y) {M : Matrix X Z ℂ} (h : Mᴴ * M = 1) :
    (reverse e M)ᴴ * reverse e M = 1 := by
  ext a b
  rw [Matrix.one_apply]
  have he : ((reverse e M)ᴴ * reverse e M) a b = (Mᴴ * M) b a := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    symm
    refine Fintype.sum_equiv e _ _ fun x => ?_
    rw [Matrix.conjTranspose_apply,Matrix.conjTranspose_apply,reverse_entry,reverse_entry,
      star_star,mul_comm]
  rw [he,h,Matrix.one_apply]
  simp only [eq_comm]

theorem reverse_proj [Fintype Z] (e : X ≃ Y) (M : Matrix X Z ℂ) :
    reverse e M * (reverse e M)ᴴ = (M * Mᴴ)ᵀ.submatrix e.symm e.symm := by
  ext y z
  obtain ⟨i,rfl⟩ := e.surjective y
  obtain ⟨j,rfl⟩ := e.surjective z
  simp only [Matrix.submatrix_apply,Equiv.symm_apply_apply,Matrix.transpose_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,reverse_entry,star_star,mul_comm]

theorem ranks (N : Sites S I B) (p : Σ v, I v) :
    (N.rho (N.σ p)).rank = (N.rho p).rank := by
  obtain ⟨c,hc,he⟩ := N.balanced p
  have hh := congrArg Matrix.rank he
  rw [Matrix.rank_transpose,Matrix.rank_submatrix,
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)] at hh
  exact hh

theorem Core.right (F : N.Core p) :
    N.rho p * (F.inc * F.incᴴ) = N.rho p := by
  have h := congrArg Matrix.conjTranspose F.active
  have he : (N.rho p)ᴴ = N.rho p :=
    (Change.reduced_psd (N.ket p.1) (Change.Bundle.one (Local I B p.1) p.2)).isHermitian.eq
  rwa [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,he] at h

theorem Core.opposite_active (F : N.Core p) :
    (reverse (N.e p) F.inc * (reverse (N.e p) F.inc)ᴴ) * N.rho (N.σ p) =
      N.rho (N.σ p) := by
  obtain ⟨c,_,he⟩ := N.balanced p
  have h : ((N.rho (N.σ p)).submatrix (N.e p) (N.e p))ᵀ = c • N.rho p := he
  have ha : (F.inc * F.incᴴ)ᵀ * ((N.rho (N.σ p)).submatrix (N.e p) (N.e p)) =
      ((N.rho (N.σ p)).submatrix (N.e p) (N.e p)) := by
    apply Matrix.transpose_injective
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,h,Matrix.smul_mul,F.right]
  rw [reverse_proj]
  have ht := congrArg (fun M : Op (B p) => M.submatrix (N.e p).symm (N.e p).symm) ha
  simp only [← Matrix.submatrix_mul_equiv _ _ _ (N.e p).symm _,Matrix.submatrix_submatrix,
    Equiv.self_comp_symm,Matrix.submatrix_id_id] at ht
  exact ht

def Core.dual (F : N.Core p) : N.Core (N.σ p) where
  n := F.n
  positive := F.positive
  inc := reverse (N.e p) F.inc
  dim := (N.ranks p).trans F.dim
  iso := reverse_iso _ F.iso
  gate := by
    rw [reverse_proj]
    exact (N.dual p).inverse.move (allows_dual F.gate)
  active := F.opposite_active

theorem Core.dual_entry (F : N.Core p) (x : B p) (a : Fin F.n) :
    F.dual.inc (N.e p x) a = star (F.inc x a) :=
  reverse_entry _ _ _ _

end Sites

end Holant.Pauli

