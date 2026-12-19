import Holant.ChannelFlagCoverWord

/-!
# Regular covers

Left multiplication glues sheets. Right multiplication is the deck
action. In particular translating the family of corrections by a
deck transformation preserves both the tensor and its initial form.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Packed

open Module Finset
open scoped Classical

variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

namespace Cover

variable {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ]


variable (σ : C × Bool → Γ)

def regular : C × Bool → Equiv.Perm Γ := fun i => Equiv.mulLeft (σ i)

def right (γ : Γ) : Equiv.Perm ((Γ × C) × Bool) :=
  ((Equiv.mulRight γ).prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _)

def deck (γ : Γ) : Equiv.Perm (Word (Γ × C) D) where
  toFun x := x ∘ right γ
  invFun x := x ∘ (right γ).symm
  left_inv x := by ext; simp
  right_inv x := by ext; simp

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype Γ] [DecidableEq Γ] in
theorem deck_page (γ : Γ) (x : Word (Γ × C) D) (t : Γ) :
    pages (regular σ) (deck γ x) t = pages (regular σ) x (t*γ) := by
  funext i
  change x ((σ i * t * γ,i.1),i.2) = x ((σ i * (t*γ),i.1),i.2)
  rw [mul_assoc]

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [DecidableEq Γ] in
theorem deck_copy (γ : Γ) (f : Tensor K C D) (x : Word (Γ × C) D) :
    copy (regular σ) f (deck γ x) = copy (regular σ) f x :=
  Fintype.prod_equiv (Equiv.mulRight γ) _ _ fun t => congrArg f (deck_page σ γ x t)

omit [DecidableEq C] [Fintype D] [DecidableEq D] [DecidableEq Γ] in
theorem deck_weight (γ : Γ) (w : C → D → ℝ) (x : Word (Γ × C) D) :
    weight (raised w) (deck γ x) = weight (raised w) x :=
  Fintype.sum_equiv (right γ) _ _ fun _ => rfl

omit [DecidableEq C] [DecidableEq Γ] in
theorem deck_kernel (γ : Γ) (a : Board K Γ C D) (x y : Word (Γ × C) D) :
    kernel (shift γ a) (deck γ x) (deck γ y) = kernel a x y :=
  Fintype.prod_equiv (right γ) _ _ fun _ => rfl

theorem deck_act (γ : Γ) (a : Board K Γ C D) (f : Tensor K C D) (x : Word (Γ × C) D) :
    act (shift γ a) (copy (regular σ) f) (deck γ x) = act a (copy (regular σ) f) x := by
  rw [act,act,← Equiv.sum_comp (deck γ)]
  exact sum_congr rfl fun y _ => by rw [deck_kernel,deck_copy]

def solutions (f : Tensor K C D) (w : C → D → ℝ) : Set (Board K Γ C D) :=
  {a | Near (raised w) a ∧ act a (copy (regular σ) f) = grade (copy (regular σ) f) (raised w)}

theorem solutions_family (f : Tensor K C D) (w : C → D → ℝ) :
    Family w (solutions σ f w) := by
  refine ⟨fun _ h => h.1,?_,?_⟩
  · rintro a ⟨⟨ha,he⟩,h⟩ γ
    have hs : Filtered (raised w) (raised w) (shift γ a) := fun x => ha (x.1*γ,x.2)
    refine ⟨⟨hs,funext fun x => congrFun he (x.1*γ,x.2)⟩,?_⟩
    funext y
    obtain ⟨x,rfl⟩ := (deck γ).surjective y
    rw [deck_act,h,grade,grade,deck_weight,deck_copy]
  · rintro a ⟨ha,h₁⟩ b ⟨hb,h₂⟩ c ⟨hc,h₃⟩
    refine ⟨(ha.mul hb.inv).mul hc,?_⟩
    rw [act_mul,act_mul,h₃,← h₂,← act_mul b⁻¹ b,inv_mul_cancel,act_one,h₁,h₂]


end Cover

end Packed

end Holant.Channel.Filtration