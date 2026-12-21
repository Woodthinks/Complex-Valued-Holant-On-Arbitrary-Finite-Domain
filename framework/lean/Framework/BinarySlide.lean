import Framework.SlotCommutator

/-! At a binary label, the sliding equation for a self-adjoint operator is precisely commutation with the transfer. Reversing the label gives the transpose. -/
set_option autoImplicit false
set_option maxHeartbeats 1120000
noncomputable section
namespace Holant.Framework.Sliding
open Matrix PortSpan Structure
variable {D : Type} [Fintype D] [DecidableEq D]

def table (g : Tensor D 2) : Matrix D D ℂ := Matrix.of fun i j => g ![i,j]

theorem two (g : Tensor D 2) (M : Matrix D D ℂ) (x y : D) :
    act g 0 M ![x,y]=(Mᵀ*table g) x y ∧ act g 1 M ![x,y]=(table g*M) x y := by
  have l (z : D) : Function.update ![x,y] 0 z=![z,y] := by
    funext i
    fin_cases i <;> simp
  have r (z : D) : Function.update ![x,y] 1 z=![x,z] := by
    funext i
    fin_cases i <;> simp
  simp only [evaluate,mulVec,dotProduct,Matrix.mul_apply,cons_val_zero,cons_val_one,
    slice,l,r,table,of_apply,transpose_apply,mul_comm,and_self]

theorem binary (g : Tensor D 2) {M : Matrix D D ℂ} (s : Mᵀ=M) :
    Slides M g ↔ Commute M (table g) := by
  constructor
  · intro h
    change M*table g=table g*M
    ext x y
    obtain ⟨a,b⟩ := two g M x y
    rw [s] at a
    rw [← a,← b,h.site 0 1]
  intro h
  have t : act g 0 M=act g 1 M := by
    funext z
    have u : z=![z 0,z 1] := by funext i;fin_cases i <;> rfl
    obtain ⟨a,b⟩ := two g M (z 0) (z 1)
    rw [s,h.eq] at a
    rw [u]
    exact a.trans b.symm
  intro i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact t
  · exact t.symm
  · rfl

def matrix {n : ℕ} (g : Tensor D n) (u : n=2) := table (u ▸ g : Tensor D 2)

theorem reversed {n : ℕ} (g : Tensor D n) (u : n=2)
    {M : Matrix D D ℂ} (s : Mᵀ=M) (h : Slides M g) :
    Commute M (matrix g u) ∧ Commute M (matrix g u)ᵀ := by
  subst n
  have t := (binary g s).mp h
  have b := congrArg Matrix.transpose t.eq.symm
  rw [transpose_mul,transpose_mul,s] at b
  exact ⟨t,b⟩

end Holant.Framework.Sliding
