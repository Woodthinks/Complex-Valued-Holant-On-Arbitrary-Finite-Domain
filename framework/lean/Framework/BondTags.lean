import Framework.RadicalChannels

/-! Each edge chooses one of four terms. A radical end is paired with a free end. The other two choices have equal tags at their two ends. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace Holant.Framework.Reached
open Matrix
variable {D : Type} [Fintype D] [DecidableEq D]
variable {W : Submodule ℂ (D → ℂ)} {n : ℕ} (u : Frame W n)

inductive Tag
  | main
  | dark
  | radial
  | free
  deriving DecidableEq

abbrev Choice := Bool ⊕ Bool

def tag : Choice → Bool → Tag
  | .inl true, _ => .main
  | .inl false, _ => .dark
  | .inr true, false | .inr false, true => .radial
  | .inr true, true | .inr false, false => .free

def Frame.edge : Choice → Matrix D D ℂ
  | .inl true => u.core
  | .inl false => u.dark
  | .inr true => u.rad
  | .inr false => u.radᵀ

def Frame.side : Choice → Bool → Matrix D D ℂ
  | .inl true, _ => u.core
  | .inl false, false => u.dark
  | .inl false, true => 1-u.Aᵀ
  | .inr true, false | .inr false, true => u.rad
  | .inr true, true | .inr false, false => 1

structure Fits (A : Matrix D D ℂ) (c : Tag) (X : Matrix D D ℂ) : Prop where
  inside : c=.main ∨ c=.radial → A*X=X
  kills : c=.dark ∨ c=.radial → Xᵀ*A=0

theorem Frame.tags (c : Choice) (e : Bool) : Fits u.A (tag c e) (u.side c e) := by
  have a : u.darkᵀ*u.A=0 := by rw [u.dark_symm,u.dark_out]
  have b : (1-u.A)*u.A=0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,
      u.idem,sub_self]
  rcases c with (t|t) <;> cases t <;> cases e <;>
    constructor <;> simp [tag,side,u.core_in,u.rad_in,u.rad_out,a,b]

theorem Frame.ends (c : Choice) : u.side c false*(u.side c true)ᵀ=u.edge c := by
  rcases c with (t|t) <;> cases t <;>
    simp [edge,side,u.core_symm,u.core_idem,Matrix.mul_sub,u.dark_out]

theorem Frame.identity : (∑ c, u.edge c)=1 := by
  rw [Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_bool,← add_assoc]
  exact u.resolve

end Holant.Framework.Reached
