import Framework.Weyl
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Trace-dual coordinates for real and complex Pauli systems. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Framework
open Module Matrix

variable {K D I : Type} [Field K] [Fintype D] [Fintype I] [DecidableEq I]

structure CapBasis (K D I : Type) [Field K] [Fintype D] [Fintype I] [DecidableEq I] where
  L : I → Matrix D D K
  dual : I → Matrix D D K
  card : Fintype.card I = Fintype.card D ^ 2
  delta : ∀ i j, trace ((dual i)ᵀ * L j) = if j=i then 1 else 0

namespace CapBasis
variable (B : CapBasis K D I)

def coeff (M : Matrix D D K) (i : I) := trace ((B.dual i)ᵀ*M)

theorem extract (c : I → K) (i : I) :
    B.coeff (∑ j, c j • B.L j) i = c i := by
  simp [coeff,Matrix.mul_sum,trace_sum,B.delta,mul_ite]

theorem independent : LinearIndependent K B.L := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h i
  rw [← B.extract c i,h]
  simp [coeff]

variable [Nonempty I]

def basis : Basis I K (Matrix D D K) :=
  basisOfLinearIndependentOfCardEqFinrank B.independent
    (by simp [B.card,finrank_matrix,sq])

theorem basis_eq : ⇑B.basis = B.L :=
  coe_basisOfLinearIndependentOfCardEqFinrank _ _

theorem expand (M : Matrix D D K) : ∑ j, B.coeff M j • B.L j = M := by
  have t := B.basis.sum_repr M
  rw [B.basis_eq] at t
  have h (i : I) : B.coeff M i = B.basis.repr M i :=
    (congrArg (fun N => B.coeff N i) t.symm).trans (B.extract _ i)
  simp only [h]
  exact t

theorem span : Submodule.span K (Set.range B.L) = ⊤ := by
  rw [← B.basis_eq]
  exact B.basis.span_eq

omit [Nonempty I] in
theorem coeff_line (x : K) (j i : I) :
    B.coeff (x • B.L j) i = if j=i then x else 0 := by
  simp only [coeff,Matrix.mul_smul,trace_smul,B.delta,smul_eq_mul]
  split <;> simp

theorem on_line (M : Matrix D D K) :
    (∃ (j : I) (x : K), M = x • B.L j) ↔
    ∀ i j, B.coeff M i ≠ 0 → B.coeff M j ≠ 0 → i=j := by
  constructor
  · rintro ⟨u,x,rfl⟩ i j hi hj
    rw [B.coeff_line] at hi hj
    grind
  · intro h
    by_cases e : ∃ i, B.coeff M i ≠ 0
    · obtain ⟨i,hi⟩ := e
      refine ⟨i,B.coeff M i,?_⟩
      have z (j : I) (_ : j ∈ Finset.univ) (ne : j ≠ i) : B.coeff M j • B.L j = 0 := by
        have eq : B.coeff M j = 0 := by by_contra hj; exact ne (h j i hj hi)
        rw [eq,zero_smul]
      exact (B.expand M).symm.trans (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) z)
    · push Not at e
      refine ⟨Classical.arbitrary I,0,?_⟩
      simpa [e] using (B.expand M).symm

end CapBasis

namespace Weyl
variable [Field D] [DecidableEq D] {ψ : AddChar D ℂ}

def system (hψ : ψ.IsPrimitive) : CapBasis ℂ D (D × D) where
  L u := W ψ u.1 u.2
  dual u := (Fintype.card D : ℂ)⁻¹ • W ψ u.1 (-u.2)
  card := by simp [sq]
  delta := by
    rintro ⟨a,b⟩ ⟨c,e⟩
    have hn : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Matrix.transpose_smul,Matrix.smul_mul,trace_smul,cap ψ hψ,
      smul_eq_mul,neg_inj,Prod.mk.injEq]
    by_cases h : a=c ∧ b=e
    · simp [h.1,h.2,hn]
    · have g : ¬(c=a ∧ e=b) := fun k => h ⟨k.1.symm,k.2.symm⟩
      simp [h,g]

theorem fourier (hψ : ψ.IsPrimitive) (M : Matrix D D ℂ) :
    ∑ u : D × D, ((Fintype.card D : ℂ)⁻¹ * trace ((W ψ u.1 (-u.2))ᵀ * M)) •
      W ψ u.1 u.2 = M := by
  simpa only [CapBasis.coeff,system,transpose_smul,Matrix.smul_mul,trace_smul,smul_eq_mul]
    using (system hψ).expand M

end Weyl
end Holant.Framework
