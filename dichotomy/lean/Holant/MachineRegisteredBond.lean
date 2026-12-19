import Holant.MachinePureMatching
import Holant.MachineRouteIntegralPrimal

/-! At a nontrivial terminal slot, a distinct partner that is not a pure
bond has the product of the two individual reduced densities. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change.Ready
open Bundle
open scoped Kronecker

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  {f : Config D → ℂ} (h : Ready f) {i j : I}

theorem product_of_not_bond (distinct : j ≠ i) (nontrivial : 1 < h.ranks.dim i)
    (notBond : ¬ h.Bond i j) :
    reduced f ((one D j).add i (by simpa using distinct.symm)) =
      reduced f (one D i) ⊗ₖ reduced f (one D j) := by
  refine h.product (one D j) (by simpa using distinct.symm) nontrivial ?_
  exact (h.ranks.pair nontrivial distinct).resolve_right (fun e => notBond ⟨nontrivial,distinct,e.2⟩)

end Holant.Pauli.Change.Ready

namespace Holant.Oracle.Transfer
open Matrix Descent Channel.Filtration.Link Oracle.Chart.Transfer ClassicalSum.Cycle
open scoped Classical Kronecker

variable {A B K : Type} [Fintype A] [Fintype B] [Field K] (ν : Place K)

omit [Fintype A] in
theorem product_lift_of_endpoints {P₀ Q₀ : Matrix A A ℂ} {P Q : Matrix A A K}
    (left : Along ν P₀ P) (right : Along ν Q₀ Q) : Along ν (P₀ ⊗ₖ Q₀ᵀ) (P ⊗ₖ Qᵀ) := by
  obtain ⟨p,hp,hp₀⟩ := left
  obtain ⟨q,hq,hq₀⟩ := right
  refine ⟨p ⊗ₖ qᵀ,?_,?_⟩
  · ext a b
    exact congrArg₂ (· * ·) (congrFun (congrFun hp a.1) b.1) (congrFun (congrFun hq b.2) a.2)
  · ext a b
    change ν.reduce (p a.1 b.1 * q b.2 a.2) = P a.1 b.1 * Q b.2 a.2
    rw [map_mul]
    exact congrArg₂ (· * ·) (congrFun (congrFun hp₀ a.1) b.1) (congrFun (congrFun hq₀ b.2) a.2)

theorem projective_product_of_reads {P₀ Q₀ : Matrix A A ℂ} {P Q : Matrix A A K}
    {L₀ : MapOn A ℂ} {R : MapOn A K}
    (left : Along ν P₀ P) (right : Along ν Q₀ Q) (hP : Transition.Support P) (hQ : Transition.Support Q)
    (read : Reads ν.A.subtype ν.reduce L₀ R) (live : R ≠ 0)
    (product : ∃ c : ℂ, c ≠ 0 ∧ L₀ = c • (P₀ ⊗ₖ Q₀ᵀ)) : ∃ c : K, c ≠ 0 ∧ R = c • (P ⊗ₖ Qᵀ) := by
  obtain ⟨c,hc,hs⟩ := product
  have p : ∃ i j, P i j ≠ 0 := by
    by_contra! hp
    exact hP.unit (by rw [show P = 0 from Matrix.ext hp,Matrix.trace_zero])
  have q : ∃ i j, Q i j ≠ 0 := by
    by_contra! hq
    exact hQ.unit (by rw [show Q = 0 from Matrix.ext hq,Matrix.trace_zero])
  obtain ⟨a,b,ha⟩ := p
  obtain ⟨d,e,hd⟩ := q
  have hprod : P ⊗ₖ Qᵀ ≠ 0 := by
    intro he
    exact mul_ne_zero ha hd (congrFun (congrFun he (a,e)) (b,d))
  have e : P₀ ⊗ₖ Q₀ᵀ = c⁻¹ • L₀ := by rw [hs,smul_smul,inv_mul_cancel₀ hc,one_smul]
  exact read.projective_of_lift (product_lift_of_endpoints ν left right) ⟨c⁻¹,e⟩ live hprod

theorem residue_line_yields_bond {P₀ Q₀ : Matrix A A ℂ} {P Q : Matrix A A K}
    {L₀ : MapOn A ℂ} {F : Matrix (A × A) B K} {G : Matrix B (A × A) K}
    {bond : Prop} (left : Along ν P₀ P) (right : Along ν Q₀ Q) (hP : Transition.Support P)
    (hQ : Transition.Support Q) (dim : 1 < P.rank)
    (read : Reads ν.A.subtype ν.reduce L₀ (F * G)) (live : F * G ≠ 0)
    (product : ¬bond → ∃ c : ℂ, c ≠ 0 ∧ L₀ = c • (P₀ ⊗ₖ Q₀ᵀ)) (line : OneLine F) : bond := by
  by_contra h
  obtain ⟨d,hd,he⟩ := projective_product_of_reads ν left right hP hQ read live (product h)
  exact product_not_line hd hQ dim he line

theorem residue_nonreset_yields_bond {P₀ Q₀ : Matrix A A ℂ} {P Q : Matrix A A K}
    {L₀ : MapOn A ℂ} {R : MapOn A K} {bond : Prop}
    (left : Along ν P₀ P) (right : Along ν Q₀ Q) (hP : Transition.Support P) (hQ : Transition.Support Q)
    (read : Reads ν.A.subtype ν.reduce L₀ R) (live : R ≠ 0)
    (product : ¬bond → ∃ c : ℂ, c ≠ 0 ∧ L₀ = c • (P₀ ⊗ₖ Q₀ᵀ)) (nonreset : densityBox P R ≠ Transition.Z P Q) :
    bond := by
  by_contra h
  obtain ⟨c,hc,rfl⟩ := projective_product_of_reads ν left right hP hQ read live (product h)
  exact nonreset (densityBox_product hP hQ hc)

theorem projector_rank_of_frame {X : Type} [Fintype X] [DecidableEq X]
    {P : Matrix A A K} (U : Matrix A X K) (V : Matrix X A K)
    (cover : U * V = P) (inverse : V * U = 1) : P.rank = Fintype.card X := by
  apply Nat.le_antisymm
  · rw [← cover]
    exact (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)
  · have h : (V * P * U).rank ≤ P.rank :=
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    have e : V * P * U = 1 := by rw [← cover,← Matrix.mul_assoc V U V,inverse,Matrix.one_mul,inverse]
    rwa [e,Matrix.rank_one] at h

theorem projector_trace_of_frame {X : Type} [Fintype X] [DecidableEq X]
    {P : Matrix A A K} (U : Matrix A X K) (V : Matrix X A K)
    (cover : U * V = P) (inverse : V * U = 1) : P.trace = Fintype.card X := by
  rw [← cover,Matrix.trace_mul_comm,inverse,Matrix.trace_one]

theorem projector_trace_ne_one {X : Type} [Fintype X] [DecidableEq X]
    {P : Matrix A A K} (U : Matrix A X K) (V : Matrix X A K)
    (cover : U * V = P) (inverse : V * U = 1) {p : ℕ} [CharP K p]
    (dim : 1 < Fintype.card X) (large : Fintype.card X < p) : P.trace ≠ 1 := by
  rw [projector_trace_of_frame U V cover inverse]
  intro eq
  have zero : ((Fintype.card X - 1 : ℕ) : K) = 0 := by
    rw [Nat.cast_sub dim.le,Nat.cast_one,eq,sub_self]
  have dvd := (CharP.cast_eq_zero_iff K p (Fintype.card X - 1)).mp zero
  have h := Nat.le_of_dvd (show 0 < Fintype.card X - 1 by omega) dvd
  omega

end Holant.Oracle.Transfer
