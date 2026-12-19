import Holant.ChannelFlagScanTensor

/-!
# Trace contraction of the neighboring index

Both the one-copy marginal and the two-copy contraction respect the
filtration. The latter produces an operator on the two retained slots.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace ReplayOp

open Matrix Finset Controlled Link
open scoped Classical Kronecker

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

variable (G : View K X) (H : View K Y) (I : View K Z)

variable {R : Type} [CommRing R]

def trR (A : Op R (X × Y)) : Op R X := Matrix.of fun i j => ∑ y, A (i,y) (j,y)

def clasp (A : Op R (X × Y)) (B : Op R (Z × Y)) : Op R (X × Z) :=
  Matrix.of fun i j => ∑ y, ∑ z, A (i.1,y) (j.1,z) * B (i.2,z) (j.2,y)

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
theorem trR_product (A : Op R X) (B : Op R Y) : trR (A ⊗ₖ B) = trace B • A := by
  ext i j
  simp only [trR,Matrix.of_apply,kronecker_apply,← mul_sum,Matrix.smul_apply,smul_eq_mul,
    Matrix.trace,diag_apply]
  exact mul_comm _ _

omit [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem clasp_product (A : Op R X) (B : Op R Y) (C : Op R Z) (D : Op R Y) :
    clasp (A ⊗ₖ B) (C ⊗ₖ D) = Matrix.trace (B*D) • (A ⊗ₖ C) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [clasp,Matrix.of_apply,kronecker_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.trace,diag_apply,Matrix.mul_apply,Finset.sum_mul]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
theorem trR_add (A B : Op R (X × Y)) : trR (A+B) = trR A + trR B := by
  ext i j; simp [trR,sum_add_distrib]

omit [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem clasp_add (A B : Op R (X × Y)) (C : Op R (Z × Y)) :
    clasp (A+B) C = clasp A C + clasp B C := by
  ext i j; simp [clasp,add_mul,sum_add_distrib]

omit [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem clasp_add' (A : Op R (X × Y)) (B C : Op R (Z × Y)) :
    clasp A (B+C) = clasp A B + clasp A C := by
  ext i j; simp [clasp,mul_add,sum_add_distrib]

theorem View.closeRight (A : Op K (X × Y)) :
    conj G.g (trR A) = trR (conj (G.pair H).g A) := by
  induction A using kron_induct with
  | h₀ => ext; simp [trR,conj,Matrix.mul_apply]
  | h₁ A B ha hb => rw [trR_add,conjugate_add,conjugate_add,trR_add,ha,hb]
  | h₂ A B => rw [View.product,trR_product,trR_product,View.trace,conjugate_scalar]

theorem View.contractRight (A : Op K (X × Y)) (B : Op K (Z × Y)) :
    conj (G.pair I).g (clasp A B) =
      clasp (conj (G.pair H).g A) (conj (I.pair H).g B) := by
  induction A using kron_induct with
  | h₀ => ext; simp [clasp,conj,Matrix.mul_apply]
  | h₁ A C ha hc => rw [clasp_add,conjugate_add,conjugate_add,clasp_add,ha,hc]
  | h₂ A C =>
    induction B using kron_induct with
    | h₀ => ext; simp [clasp,conj,Matrix.mul_apply]
    | h₁ B D hb hd => rw [clasp_add',conjugate_add,conjugate_add,clasp_add',hb,hd]
    | h₂ B D =>
      rw [View.product,View.product,clasp_product,clasp_product,← Controlled.conj_mul,
        View.trace,conjugate_scalar,View.product]

variable {G H I} {A : Op K (X × Y)} {B : Op K (Z × Y)} {r : ℝ}

theorem trace_layer (h : A ∈ layer (G.pair H) r) : trR A ∈ layer G r := by
  change Bound _ _ _ _
  rw [View.closeRight G H]
  intro i j e
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero e
  simpa [View.pair] using bound h (i,k) (j,k) hk

theorem Stable.trace_right (h : Stable (G.pair H) A) : Stable G (trR A) := trace_layer h

theorem Stable.clasp_right (ha : Stable (G.pair H) A) (hb : Stable (I.pair H) B) :
    Stable (G.pair I) (clasp A B) := by
  rw [stable,View.contractRight G H I]
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero e
  obtain ⟨l,_,hl⟩ := exists_ne_zero_of_sum_ne_zero hk
  have h₁ := stable.mp ha (i,k) (j,l) (left_ne_zero_of_mul hl)
  have h₂ := stable.mp hb (x,l) (y,k) (right_ne_zero_of_mul hl)
  simp only [View.pair] at h₁ h₂ ⊢
  linarith


end ReplayOp
end Holant.Channel.Filtration