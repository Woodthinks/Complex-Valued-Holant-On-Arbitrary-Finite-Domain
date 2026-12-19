import Holant.ChannelFlagScanSpectra

/-!
# The nonzero spectrum of a matched state
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Spectra

open Matrix Finset Holant.Pauli
open scoped Classical ComplexOrder MatrixOrder Kronecker

variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [DecidableEq X] [DecidableEq Y] [DecidableEq I] [DecidableEq J]
    {L H : Set ℂ} {n : ℕ}

def tensor (u : X → ℂ) (v : Y → ℂ) := fun q : X × Y => u q.1 * v q.2

omit [DecidableEq X] [DecidableEq Y] in
theorem dot (u x : X → ℂ) (v y : Y → ℂ) :
    star (tensor u v) ⬝ᵥ tensor x y = (star u ⬝ᵥ x) * (star v ⬝ᵥ y) := by
  simp only [dotProduct,tensor,Pi.star_apply,star_mul,Fintype.sum_prod_type,sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

variable (M : Blocks X Y)

def leg (s : M.BC) (a : M.A s.1) :=
  tensor (M.L.vec ⟨s.1,a,s.2.1⟩) (M.R.vec ⟨s.1,a,s.2.2⟩)

omit [DecidableEq X] [DecidableEq Y] in
theorem leg_equal (s : M.BC) (a b : M.A s.1) :
    star (leg M s a) ⬝ᵥ leg M s b = if a = b then 1 else 0 := by
  rw [leg,leg,dot,M.L.orth,M.R.orth]
  by_cases h : a = b <;> simp [h]

omit [DecidableEq X] [DecidableEq Y] in
theorem leg_different {s t : M.BC} (h : s ≠ t) (a : M.A s.1) (b : M.A t.1) :
    star (leg M s a) ⬝ᵥ leg M t b = 0 := by
  rw [leg,leg,dot,M.L.orth,M.R.orth]
  split_ifs with h₁ h₂
  · exfalso
    obtain ⟨i,r,q⟩ := s
    obtain ⟨j,k,l⟩ := t
    obtain rfl : i = j := (Sigma.mk.inj h₁).1
    simp only [Sigma.mk.injEq,heq_eq_eq,Prod.mk.injEq,eq_self,true_and] at h₁ h₂
    exact h (by rw [h₁.2,h₂.2])
  all_goals simp

def pure (s : M.BC) :=
  ∑ a : M.A s.1, (M.eta s.1).coeff a • leg M s a

omit [DecidableEq X] [DecidableEq Y] in
theorem pure_orth (s t : M.BC) :
    star (pure M s) ⬝ᵥ pure M t = if s = t then 1 else 0 := by
  simp only [pure,star_sum,star_smul,Amplitudes.coeff_star,sum_dotProduct,
    smul_dotProduct,dotProduct_sum,dotProduct_smul,smul_eq_mul]
  by_cases h : s = t
  · subst t
    simpa [leg_equal,← sq,Amplitudes.mass] using (M.eta s.1).total
  simp [h,leg_different M h]

def joint : Frame (X × Y) M.BC := ⟨pure M,pure_orth M⟩

def weight (s : M.BC) :=
  M.p.mass s.1 * (M.beta s.1).mass s.2.1 * (M.theta s.1).mass s.2.2

omit [DecidableEq X] [DecidableEq Y] in
theorem kraus_vec (s : M.BC) (x : X) (y : Y) :
    M.kraus s x y =
      (M.p.coeff s.1 * (M.beta s.1).coeff s.2.1 * (M.theta s.1).coeff s.2.2) *
        (joint M).vec s (x,y) := by
  simp only [Blocks.kraus,Matrix.of_apply,joint,pure,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,leg,tensor,mul_sum,mul_assoc]

omit [DecidableEq X] [DecidableEq Y] in
theorem joint_rho : M.rho = (joint M).diagonal (weight M) := by
  ext ⟨x,y⟩ ⟨i,j⟩
  simp only [Blocks.rho,choi,Matrix.of_apply,kraus_vec,Frame.diagonal,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Frame.unit_apply,weight,Amplitudes.mass,star_mul,
    Amplitudes.coeff_star]
  exact sum_congr rfl fun _ _ => by ring

end Spectra
end Holant.Channel.Filtration