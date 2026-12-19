import Holant.QuadraticResolution
import Mathlib.Data.Matrix.Mul

/-!
# Eigenline tests in arbitrary frames

An operator having a nonzero normalized expectation must preserve
the ket with that eigenvalue. The predicate transports through a
rectangular chart and is independent of the projective representative.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Quadratic

open Matrix
variable {G D B K : Type} [Field K] [Fintype G] [Fintype D]

def Follows (v w : G → K) (M : Matrix G G K) : Prop :=
  w ⬝ᵥ (M *ᵥ v) ≠ 0 → M *ᵥ v = (w ⬝ᵥ (M *ᵥ v)) • v

namespace Follows
variable {v w : G → K} {M : Matrix G G K}

theorem scaled (h : Follows v w M) (c : K) : Follows v w (c • M) := by
  unfold Follows
  rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  intro g
  exact (congrArg (c • ·) (h (right_ne_zero_of_mul g))).trans (smul_smul _ _ _)

theorem chart [DecidableEq G] (U : Matrix D G K) (V : Matrix G D K) (h : V * U = 1)
    (a b : D → K) (hm : Follows a b (U * M * V)) :
    Follows (V *ᵥ a) (b ᵥ* U) M := by
  have t : (b ᵥ* U) ⬝ᵥ (M *ᵥ (V *ᵥ a)) = b ⬝ᵥ ((U * M * V) *ᵥ a) := by
    rw [← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc]
  intro nz
  rw [t] at nz ⊢
  have q := congrArg (fun x => V *ᵥ x) (hm nz)
  rwa [Matrix.mulVec_mulVec,← Matrix.mul_assoc,← Matrix.mul_assoc,h,
    Matrix.one_mul,← Matrix.mulVec_mulVec,Matrix.mulVec_smul] at q

end Follows

namespace Characters
variable [AddCommGroup G] [AddCommGroup B] [DecidableEq G] (P : Characters G B K)

def action (a : G) (b : B) : Matrix G G K :=
  Matrix.of (fun y x => P.line (a,b) false (y,x))

theorem step (a : G) (b : B) (v : G → K) (x : G) :
    (P.action a b *ᵥ v) (x+a) = P.val b x * v x := by
  simp [action,line,Matrix.mulVec,dotProduct]

theorem expect (v w : G → K) (a : G) (b : B) :
    w ⬝ᵥ (P.action a b *ᵥ v) = P.expectation v w a b := by
  rw [dotProduct,← Equiv.sum_comp (Equiv.addRight a)]
  simp only [Equiv.coe_addRight,step,expectation,mul_assoc]

theorem follows (v w : G → K) :
    P.Eigenlines v w ↔ ∀ a b, Follows v w (P.action a b) := by
  simp only [Eigenlines,Follows,P.expect]
  constructor
  · intro h a b ne
    funext y
    obtain ⟨x,rfl⟩ := (Equiv.addRight a).surjective y
    exact (P.step a b v x).trans (h a b ne x)
  · intro h a b ne x
    exact (P.step a b v x).symm.trans (congrFun (h a b ne) (x+a))

theorem transfer (U : Matrix D G K) (V : Matrix G D K) (h : V * U = 1) (v w : D → K)
    {I : Type} (M : I → Matrix D D K) (hm : ∀ i, Follows v w (M i))
    (carried : ∀ a b, ∃ (i : I) (c : K), U * P.action a b * V = c • M i) :
    P.Eigenlines (V *ᵥ v) (w ᵥ* U) := by
  apply (P.follows _ _).mpr
  intro a b
  apply Follows.chart U V h
  obtain ⟨i,c,r⟩ := carried a b
  rw [r]
  exact (hm i).scaled c

end Characters
end Holant.Quadratic
