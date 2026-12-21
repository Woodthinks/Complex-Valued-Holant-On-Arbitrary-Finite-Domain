import Framework.Orientations
import Framework.SignPlanes

/-! The two isotropic lines give a single ordinary equality-edge model on twice the state set. A bad sign pair annihilates the whole value, with the same rule for loops. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Framework.Incidence
open Matrix Bond Structure

variable {L : Type} [DecidableEq L]

def plane (b : Bool) : Matrix L (L × Bool) ℂ :=
  Matrix.of fun i z => if i=z.1 then Realification.v b z.2 else 0

omit [DecidableEq L] in
theorem size [Fintype L] : Fintype.card (L × Bool)=2*Fintype.card L := by
  rw [Fintype.card_prod,Fintype.card_bool,Nat.mul_comm]

theorem gram [Fintype L] (b c : Bool) :
    plane (L := L) b * (plane (L := L) c)ᵀ=if c=(!b) then 1 else 0 := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single i]
  · by_cases t : i=j
    · subst j;have q := SignLayer.bit b c; split <;> simp_all [plane]
    split <;> simp [plane,Ne.symm t,t]
  intro x h
  simp [plane,Ne.symm h]

variable {I V E : Type} {r : I → ℕ} (G : Wiring r V E Empty)
variable [Fintype V] [Fintype E] [DecidableEq E] [Fintype L]
variable (g : (i : I) → Tensor L (r i)) (a : E × Bool → Bool)

theorem legal (h : Proper a) :
    (indexed G).eval (labels G g (plane ∘ a)) Empty.elim=G.eval g Empty.elim := by
  rw [exchange,as_bonds]
  apply congrArg (value (weight G g))
  funext e
  simp only [Function.comp_apply,gram,ite_eq_left (h e)]

theorem illegal (h : ¬Proper a) :
    (indexed G).eval (labels G g (plane ∘ a)) Empty.elim=0 := by
  unfold Proper at h
  obtain ⟨e,q⟩ := not_forall.mp h
  rw [exchange]
  apply Finset.sum_eq_zero
  intro w _
  rw [Finset.prod_eq_zero (Finset.mem_univ e) ?_,mul_zero]
  simp [gram,q]

end Holant.Framework.Incidence
