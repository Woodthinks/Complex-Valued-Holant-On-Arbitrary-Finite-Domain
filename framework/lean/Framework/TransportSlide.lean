import Framework.JordanMatrix
import Framework.ChainSlides

/-! Matrix similarity transports a sliding equation and preserves the ranks of all powers. The two coordinate spaces may have different index types. -/
set_option autoImplicit false
set_option maxHeartbeats 1180000
noncomputable section
namespace Holant.Framework.Sliding
open Matrix Structure Incidence PortSpan
variable {L D : Type} [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D]
variable {A : Matrix L L ℂ} {S : Matrix D D ℂ} (U : Matrix L D ℂ) (R : Matrix D L ℂ)
variable (u : U*R=1) (v : R*U=1) (a : A*U=U*S)

include a in
theorem at_port {n : ℕ} (g : Tensor L n) (i : Fin n) :
    localize (localize g (fun _ => U)) (atSite i S)=
    localize (localize g (atSite i A)) (fun _ => U) := by
  rw [composite,composite]
  congr 1
  funext j
  by_cases h : j=i
  · subst j;simpa [atSite] using a.symm
  simp [atSite,h]

include a in
theorem slides {n : ℕ} (g : Tensor L n) (h : Slides A g) :
    Slides S (localize g (fun _ => U)) := by
  intro i j
  rw [at_port U a,at_port U a,h i j]

include u v a

theorem reverse_matrix : S*R=R*A := by
  rw [← Matrix.mul_one (R*A),← u,← Matrix.mul_assoc,Matrix.mul_assoc R A U,a,
    ← Matrix.mul_assoc R U,v,Matrix.one_mul]

omit a in
theorem dimensions : Fintype.card L=Fintype.card D := by
  have c := (Matrix.rank_mul_le_right U R).trans (Matrix.rank_le_card_height R)
  have d := (Matrix.rank_mul_le_right R U).trans (Matrix.rank_le_card_height U)
  rw [u,Matrix.rank_one] at c
  rw [v,Matrix.rank_one] at d
  exact le_antisymm c d

theorem power_ranks (k : ℕ) : (A^k).rank=(S^k).rank := by
  have e : A^k*U=U*S^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,pow_succ,Matrix.mul_assoc,a,← Matrix.mul_assoc,ih,Matrix.mul_assoc]
  have p := (Matrix.rank_mul_le_left (U*S^k) R).trans (Matrix.rank_mul_le_right U _)
  have q := (Matrix.rank_mul_le_right R (A^k*U)).trans (Matrix.rank_mul_le_left _ U)
  rw [← e,Matrix.mul_assoc,u,Matrix.mul_one] at p
  rw [e,← Matrix.mul_assoc,v,Matrix.one_mul] at q
  exact le_antisymm p q

end Holant.Framework.Sliding
