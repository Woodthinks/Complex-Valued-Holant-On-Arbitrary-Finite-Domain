import Holant.ChannelFlagOff

/-!
# Product compression without reconstructing the matched blocks
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Positive

open Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {E : J → Op X} {D : Op X}

variable {V : Type} [Fintype V] {A : Matrix X Z ℂ} {B : Matrix Y V ℂ} (M : Blocks X Y)

omit [Fintype Z] [Fintype V] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem compressed :
    (A ⊗ₖ B)ᴴ * M.rho * (A ⊗ₖ B) =
      ∑ i, ∑ b : M.B i, ∑ c : M.C i, ∑ a : M.A i, ∑ d : M.A i,
        M.wt i b c a d • ((Aᴴ * M.L.unit ⟨i,a,b⟩ ⟨i,d,b⟩ * A) ⊗ₖ
          (Bᴴ * M.R.unit ⟨i,a,c⟩ ⟨i,d,c⟩ * B)) := by
  rw [M.expansion]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,Blocks.pair,
    Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul]

set_option maxHeartbeats 1000000 in
omit [Fintype Z] [Fintype V] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem rectangle (hs : ∃ T, M.rho * T = A ⊗ₖ B) :
    ∃ (P : Op Z) (Q : Op V), (A ⊗ₖ B)ᴴ * M.rho * (A ⊗ₖ B) = P ⊗ₖ Q := by
  rw [compressed]
  by_cases h : ∃ u : M.AB, M.L.unit u u * A ≠ 0
  case neg =>
    push Not at h
    refine ⟨0,0,?_⟩
    simp only [left_kills M.L _ _ (h _),Matrix.zero_kronecker,smul_zero,sum_const_zero]
  obtain ⟨⟨i,r,z⟩,hn⟩ := h
  let P (b : M.B i) := (M.p.mass i * (M.eta i).mass r * (M.beta i).mass b) •
    (Aᴴ * M.L.unit ⟨i,r,b⟩ ⟨i,r,b⟩ * A)
  let Q (c : M.C i) := (M.theta i).mass c • (Bᴴ * M.R.unit ⟨i,r,c⟩ ⟨i,r,c⟩ * B)
  refine ⟨∑ b, P b,∑ c, Q c,?_⟩
  have hd := excluded M hs ⟨i,r,z⟩ hn
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · have eq : (∑ b, P b) ⊗ₖ (∑ c, Q c) = ∑ b, ∑ c, P b ⊗ₖ Q c := by
      ext ⟨a,b⟩ ⟨c,d⟩
      simp only [Matrix.sum_apply,kronecker_apply,sum_mul_sum]
    rw [eq]
    refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    have hk (a : M.A i) (ha : a ≠ r) : M.R.unit ⟨i,a,c⟩ ⟨i,a,c⟩ * B = 0 :=
      hd _ (fun e => ha (eq_of_heq (Sigma.mk.inj e).2).symm)
    rw [sum_eq_single_of_mem r (mem_univ _)]
    · rw [sum_eq_single_of_mem r (mem_univ _)]
      · dsimp only [P,Q]
        rw [Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul]
        congr 1
        simp only [Blocks.wt,Amplitudes.mass]
        ring
      intro d _ ht
      rw [right_kills _ _ _ (hk _ ht),Matrix.kronecker_zero,smul_zero]
    intro a _ ht
    refine sum_eq_zero fun _ _ => ?_
    rw [left_kills _ _ _ (hk _ ht),Matrix.kronecker_zero,smul_zero]
  intro j _ hj
  refine sum_eq_zero fun b _ => sum_eq_zero fun c _ =>
    sum_eq_zero fun a _ => sum_eq_zero fun d _ => ?_
  have he := hd ⟨j,a,c⟩ (fun e => hj (Sigma.mk.inj e).1.symm)
  rw [left_kills _ _ _ he,Matrix.kronecker_zero,smul_zero]

end Positive
end Holant.Channel.Filtration