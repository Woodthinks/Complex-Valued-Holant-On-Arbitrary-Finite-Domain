import Holant.ChannelFlagScanSpectrum

/-!
# One-sided normalization of a matched marginal

On the left apply the inverse on the support and leave the kernel
untouched. The left spectator disappears. Only a ratio of Schmidt
coefficients remains, and it will cancel in the second contraction.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace ReplayOp

open Matrix Finset Controlled Link
open scoped Classical Kronecker

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

open Holant.Descent

variable {v : Place K} {G : View K X} {H : View K Y} {I : View K Z}
    {A B : Op ℂ X} {C : Op ℂ Y}

open Holant.Pauli
open scoped ComplexOrder MatrixOrder
variable {J : Type} [Fintype J]

open Holant.Pauli.MatchedSpace Holant.Pauli.Center
variable (M : Blocks X Y)

def normalized := (M.L.diagonal (M.leftWeight)⁻¹ ⊗ₖ (1 : Op ℂ Y)) * M.rho

def ratio (i : Fin M.n) (a d : M.A i) (c : M.C i) :=
  (M.theta i).mass c * (M.eta i).coeff d / (M.eta i).coeff a

def component (i : Fin M.n) (a d : M.A i) (c : M.C i) :=
  ratio M i a d c • (M.shared i a d ⊗ₖ M.R.unit ⟨i,a,c⟩ ⟨i,d,c⟩)

omit [DecidableEq X] [DecidableEq Y] in
theorem ratio_weight (i : Fin M.n) (a d : M.A i) (b : M.B i) (c : M.C i) :
    M.wt i b c a d * (M.leftWeight ⟨i,a,b⟩)⁻¹ = ratio M i a d c := by
  have hp := M.p.mass_ne_zero i
  have hb := (M.beta i).mass_ne_zero b
  have ha := (M.eta i).coeff_ne_zero a
  rw [Blocks.leftWeight,Blocks.wt,ratio,show (M.eta i).mass a = (M.eta i).coeff a ^ 2 from rfl]
  field_simp

omit [DecidableEq X] in
theorem piece_normalized (i : Fin M.n) (a d : M.A i) (b : M.B i) (c : M.C i) :
    (M.L.diagonal (M.leftWeight)⁻¹ ⊗ₖ (1 : Op ℂ Y)) *
      (M.wt i b c a d • M.pair i b c a d) =
    ratio M i a d c • (M.L.unit ⟨i,a,b⟩ ⟨i,d,b⟩ ⊗ₖ M.R.unit ⟨i,a,c⟩ ⟨i,d,c⟩) := by
  rw [Blocks.pair,Matrix.mul_smul,← mul_kronecker_mul,Frame.diagonal_mul,Matrix.one_mul,
    smul_kronecker,smul_smul,Pi.inv_apply,ratio_weight]

omit [DecidableEq X] [DecidableEq Y] in
theorem rho_ordered :
    M.rho = ∑ i, ∑ a : M.A i, ∑ d : M.A i, ∑ c : M.C i, ∑ b : M.B i,
      M.wt i b c a d • M.pair i b c a d := by
  rw [M.expansion]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  have h := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (p : M.C i × M.B i) (q : M.A i × M.A i) =>
      M.wt i p.2 p.1 q.1 q.2 • M.pair i p.2 p.1 q.1 q.2)
  simpa only [Fintype.sum_prod_type] using h

omit [DecidableEq X] in
theorem expansion_normalized :
    normalized M =
      ∑ i, ∑ a : M.A i, ∑ d : M.A i, ∑ c : M.C i, component M i a d c := by
  rw [normalized,rho_ordered]
  simp only [Matrix.mul_sum,piece_normalized]
  refine sum_congr rfl fun i _ => sum_congr rfl fun a _ =>
    sum_congr rfl fun d _ => sum_congr rfl fun c _ => ?_
  ext ⟨x,y⟩ ⟨z,t⟩
  simp only [component,Blocks.shared,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.kronecker_apply,sum_mul,mul_sum]

theorem normalized_at (h : At v (G.pair H) M.rho)
    (hs : Replay.cut (Good v) M) : At v (G.pair H) (normalized M) :=
  ((h.inverse_left hs.1).pair (At.one v H)).mul h


end ReplayOp
end Holant.Channel.Filtration