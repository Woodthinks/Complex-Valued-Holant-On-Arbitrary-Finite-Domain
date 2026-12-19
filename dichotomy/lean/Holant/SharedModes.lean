import Holant.MatchedSpectral
import Holant.ChannelPowers

/-! The support frame of a matched operator, indexed by the two spectator indices. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {X Y I : Type} [Fintype X] [Fintype Y]

namespace Blocks
variable (M : Blocks X Y)

def atomVec (s : M.BC) (a : M.A s.1) (x : X × Y) :=
  M.L.vec ⟨s.1,a,s.2.1⟩ x.1 * M.R.vec ⟨s.1,a,s.2.2⟩ x.2

def mode (s : M.BC) (x : X × Y) :=
  ∑ a : M.A s.1, (M.eta s.1).coeff a * M.atomVec s a x

theorem atom_inner (s t : M.BC) (a : M.A s.1) (d : M.A t.1) :
    star (M.atomVec s a) ⬝ᵥ M.atomVec t d =
      (if (⟨s.1,a,s.2.1⟩ : M.AB) = ⟨t.1,d,t.2.1⟩ then (1 : ℂ) else 0) *
      (if (⟨s.1,a,s.2.2⟩ : M.AC) = ⟨t.1,d,t.2.2⟩ then 1 else 0) := by
  rw [← M.L.orth,← M.R.orth,dotProduct,Fintype.sum_prod_type,dotProduct,dotProduct]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [Pi.star_apply,atomVec,star_mul]
  ring

theorem mode_inner (s t : M.BC) :
    star (M.mode s) ⬝ᵥ M.mode t =
      ∑ a : M.A s.1, ∑ d : M.A t.1, (M.eta s.1).coeff a * (M.eta t.1).coeff d *
        (star (M.atomVec s a) ⬝ᵥ M.atomVec t d) := by
  simp only [dotProduct,Pi.star_apply,mode,star_sum,star_mul,Amplitudes.coeff_star,
    Finset.sum_mul_sum]
  conv_rhs => simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun d _ => sum_congr rfl fun x _ => by ring

def spectrum : Frame (X × Y) M.BC where
  vec := M.mode
  orth := by
    rintro ⟨i,b,c⟩ ⟨j,q,r⟩
    rw [M.mode_inner]
    by_cases hi : i = j
    · subst j
      by_cases hb : b = q
      · subst q
        by_cases hc : c = r
        · subst r
          simp only [atom_inner,Sigma.mk.injEq,heq_eq_eq,Prod.mk.injEq,and_true,
            true_and,ite_true]
          simpa [ite_mul,mul_ite,Amplitudes.mass,sq] using (M.eta i).total
        simp [atom_inner,hc]
      simp [atom_inner,hb]
    simp [atom_inner,hi]

def eigenvalue (s : M.BC) :=
  M.p.mass s.1 * (M.beta s.1).mass s.2.1 * (M.theta s.1).mass s.2.2

theorem eigenvalue_ne (s : M.BC) : M.eigenvalue s ≠ 0 :=
  mul_ne_zero (mul_ne_zero (M.p.mass_ne_zero _) ((M.beta _).mass_ne_zero _))
    ((M.theta _).mass_ne_zero _)

theorem eigenunit (i : Fin M.n) (b : M.B i) (c : M.C i) :
    M.spectrum.unit ⟨i,b,c⟩ ⟨i,b,c⟩ = ∑ a : M.A i, ∑ d : M.A i,
      ((M.eta i).coeff a * (M.eta i).coeff d) • M.pair i b c a d := by
  ext ⟨x,y⟩ ⟨u,v⟩
  simp only [Frame.unit_apply,spectrum,mode,atomVec,star_sum,star_mul,Amplitudes.coeff_star,
    Finset.sum_mul_sum,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,pair,
    Matrix.kronecker_apply]
  refine sum_congr rfl fun a _ => sum_congr rfl fun d _ => ?_
  ring

theorem spectral : M.rho = M.spectrum.diagonal M.eigenvalue := by
  rw [M.expansion,Frame.diagonal,Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [M.eigenunit]
  simp only [Finset.smul_sum,smul_smul,wt,eigenvalue,mul_assoc]

end Blocks
end Holant.Channel
