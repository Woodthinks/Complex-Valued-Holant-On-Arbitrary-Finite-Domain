import Holant.MachineScanGauge
import Holant.ResidueIncidenceUnits

/-! A matrix preserving complex phase eigenspaces preserves their unit
phases after specialization. Multiplication by one of these residue
diagonals can therefore be dropped from the gauge of that matrix. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Transfer
open Matrix Descent
open scoped Classical Kronecker

variable {X Y K Ω : Type} [Fintype X] [Fintype Y] [Field Ω] [Field K]
  {v : Place Ω} {p : ℕ}

omit [Fintype Y] [Field K] in
theorem Along.commutes_unitAt {A : Matrix X X ℂ} {B : Matrix X X Ω} (h : Along v A B)
    (phase : X → ℂ) (comm : Commute (Matrix.diagonal phase) A) :
    Commute (Matrix.diagonal (fun i => v.unitAt p (phase i))) B := by
  obtain ⟨L,hA,hB⟩ := h
  ext i j
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases eq : phase i = phase j
  · rw [eq,mul_comm]
  · have he : phase i * A i j = A i j * phase j := by
      have hc := congrFun (congrFun comm.eq i) j
      simpa only [Matrix.diagonal_mul,Matrix.mul_diagonal] using hc
    have hz : A i j = 0 := by
      by_contra hn
      exact eq (mul_right_cancel₀ hn (he.trans (mul_comm _ _)))
    have hzero : L i j = 0 := v.A.subtype_injective (by
      change L.map v.A.subtype i j = _
      rw [hA,hz,map_zero])
    simp [← hB,hzero]

namespace BasisMap
variable [DecidableEq X] [DecidableEq Y] (a : BasisMap X Y Ω) (g : (Matrix X X Ω)ˣ)

def after : BasisMap X Y Ω where
  u := a.u * g.val
  v := g.inv * a.v
  uv := by rw [Matrix.mul_assoc _ _ (_ * _),← Matrix.mul_assoc g.val,g.val_inv,Matrix.one_mul,a.uv]
  vu := by rw [Matrix.mul_assoc,← Matrix.mul_assoc a.v,a.vu,Matrix.one_mul,g.inv_val]

theorem after_push {M : Matrix X X Ω} (comm : Commute g.val M) :
    (a.after g).push M = a.push M := by
  have fixed : g.val * M * g.inv = M := by
    rw [comm.eq,Matrix.mul_assoc,g.val_inv,Matrix.mul_one]
  calc
    (a.after g).push M = a.u * (g.val * M * g.inv) * a.v := by simp only [after,push,Matrix.mul_assoc]
    _ = a.push M := by rw [fixed]; rfl

theorem Holds.remove_commuting_change {A : Matrix X X ℂ} {B : Matrix Y Y K} {ρ : K →+* Ω}
    (h : (a.after g).Holds v ρ A B)
    (comm : ∀ T, Along v A T → Commute g.val T) : a.Holds v ρ A B := by
  obtain ⟨T,hT,he⟩ := h
  exact ⟨T,hT,he.trans (a.after_push g (comm T hT))⟩

def squareUnit (g : (Matrix X X Ω)ˣ) : (Matrix (X × X) (X × X) Ω)ˣ where
  val := g.val ⊗ₖ g.val
  inv := g.inv ⊗ₖ g.inv
  val_inv := by rw [← Matrix.mul_kronecker_mul,g.val_inv,Matrix.one_kronecker_one]
  inv_val := by rw [← Matrix.mul_kronecker_mul,g.inv_val,Matrix.one_kronecker_one]

theorem pair_after : (a.after g).pair (a.after g) = (a.pair a).after (squareUnit g) := by
  have left : (a.u * g.val) ⊗ₖ (a.u * g.val) = (a.u ⊗ₖ a.u) * (g.val ⊗ₖ g.val) :=
    by rw [← Matrix.mul_kronecker_mul]
  have right : (g.inv * a.v) ⊗ₖ (g.inv * a.v) = (g.inv ⊗ₖ g.inv) * (a.v ⊗ₖ a.v) :=
    by rw [← Matrix.mul_kronecker_mul]
  change BasisMap.mk _ _ _ _ = BasisMap.mk _ _ _ _
  congr 1

theorem Holds.remove_commuting_pair_change {A : Matrix (X × X) (X × X) ℂ}
    {B : Matrix (Y × Y) (Y × Y) K} {ρ : K →+* Ω}
    (h : ((a.after g).pair (a.after g)).Holds v ρ A B)
    (comm : ∀ T, Along v A T → Commute (g.val ⊗ₖ g.val) T) : (a.pair a).Holds v ρ A B :=
  Holds.remove_commuting_change (a.pair a) (squareUnit g) (a.pair_after g ▸ h) comm

end BasisMap
end Holant.Oracle.Chart.Transfer
