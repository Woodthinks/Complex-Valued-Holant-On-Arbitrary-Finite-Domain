import Holant.TorusMass
import Holant.TorusProject

/-! The mass of a diagonal coordinate is its marginal eigenvalue. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Gauge Mixing Matrix Finset Bundle
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {K : I → Type} [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
    {R : ∀ i, Set (Op (K i))} {g : Config K → ℂ}


namespace Torus

variable (Q : ∀ i, Rot (K i)) (g : Config K → ℂ)

theorem marginal_diagonal (i : I) (p : K i → ℝ)
    (he : realRotate (Q i) p = reduced g (one K i)) (a : K i) :
    Weight.marginal (fun x : Config K => x i) (mass Q g) a = p a := by
  let d (b : K i) : ℝ := if b = a then 1 else 0
  have e := dot_mass Q g i i d 1
  simp only [Pi.one_apply,mul_one] at e
  rw [slot_dot,(realRotate_hermitian _ _).eq,read_one,Matrix.mul_one,← he,
    realRotate,realRotate,Channel.Corners.rotateDiagonal_mul] at e
  let f := (fun b => (d b : ℂ)) * (fun b => (p b : ℂ))
  have et : trace ((Q i).val * Matrix.diagonal f * (Q i).valᴴ) = (p a : ℂ) := by
    rw [trace_mul_comm,← Matrix.mul_assoc,rot_left,Matrix.one_mul,Matrix.trace_diagonal]
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · simp [f,d]
    intro y _ hy
    simp [f,d,hy]
  rw [marginal_mass]
  exact Complex.ofReal_injective (e.symm.trans et)

theorem marginal_project {i j : I} (hij : i ≠ j)
    (hf : (reduced g (one K i)).PosDef)
    (a : K i → ℝ) (b : K j → ℝ)
    (he : realRotate (Q i) a = project g i j hij (realRotate (Q j) b)) (r : K i) :
    Weight.marginal (fun x : Config K => x i) (fun x => mass Q g x * b (x j)) r =
      Weight.marginal (fun x : Config K => x i) (fun x => mass Q g x * a (x i)) r := by
  let d (t : K i) : ℝ := if t = r then 1 else 0
  have e := project_dot g hij hf (realRotate (Q i) d) (realRotate (Q j) b)
  rw [← he,dot_mass,dot_mass,Complex.ofReal_inj] at e
  rw [marginal_mass,marginal_mass]
  exact e

end Torus
end Holant.Pauli.Change
