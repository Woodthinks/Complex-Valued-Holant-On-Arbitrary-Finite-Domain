import Holant.ChannelFlagCell

/-! A regular cover specified by one translation at every incidence. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Regular
open Physical
open scoped Classical

variable {W C Γ : Type} {I : W → Type} [Group Γ]
  (pin : (Σ v, I v) ≃ C × Bool) (σ : C × Bool → Γ)

abbrev Ports (Γ : Type) (I : W → Type) (x : Γ × W) := I x.2

def pinUp : (Σ x, Ports Γ I x) ≃ (Γ × C) × Bool where
  toFun x :=
    let a := pin ⟨x.1.2,x.2⟩
    ((σ a * x.1.1,a.1),a.2)
  invFun x :=
    let a := pin.symm (x.1.2,x.2)
    ⟨((σ (x.1.2,x.2))⁻¹ * x.1.1,a.1),a.2⟩
  left_inv := by
    rintro ⟨⟨t,v⟩,j⟩
    let a := pin ⟨v,j⟩
    let pack := fun (q : Γ) (z : Σ u, I u) => (⟨(q,z.1),z.2⟩ : Σ x, Ports Γ I x)
    exact congrArg₂ pack (inv_mul_cancel_left (σ a) t) (pin.symm_apply_apply ⟨v,j⟩)
  right_inv := by
    rintro ⟨⟨t,c⟩,b⟩
    dsimp only
    simp only [Sigma.eta,Equiv.apply_symm_apply,mul_inv_cancel_left]

theorem pinUp_apply (t : Γ) (v : W) (j : I v) :
    pinUp pin σ ⟨(t,v),j⟩ = ((σ (pin ⟨v,j⟩) * t,(pin ⟨v,j⟩).1),(pin ⟨v,j⟩).2) := rfl

theorem pinUp_symm (t : Γ) (c : C) (b : Bool) :
    (pinUp pin σ).symm ((t,c),b) =
    ⟨((σ (c,b))⁻¹ * t,(pin.symm (c,b)).1),(pin.symm (c,b)).2⟩ := rfl

variable {K D : Type}
def copies (Γ : Type) (f : Input K D I) : Input K D (Ports Γ I) := fun x => f x.2

omit [Group Γ] in
theorem copies_apply (f : Input K D I) (t : Γ) (v : W) (z : I v → D) :
    copies Γ f (t,v) z = f v z := rfl

end Holant.Channel.Filtration.Regular
