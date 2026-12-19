import Holant.ChannelFlagTint

/-!
# Replay after integral rescaling
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.ReplayOp

open Matrix Finset Controlled Pauli Descent
open scoped Classical
variable {k C V D Γ : Type} {I : V → Type} [Field k] [Fintype D] [DecidableEq D]
    [Fintype V] [DecidableEq V] [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
    {pin : (Σ u,I u) ≃ C × Bool} {p : C → D → D}
    {v : Place k} {h : Physical.Input ℂ D I} {f d : Physical.Input k D I}
    {F : C → Format D}

def Reports (pin : (Σ u,I u) ≃ C × Bool) (p : C → D → D)
    (v : Place k) (F : C → Format D) (h : Physical.Input ℂ D I) :=
  ∃ z,Tint pin p v h z ∧ Certifies pin v F z

omit [Fintype D] [Fintype V] in
theorem Certifies.reports (hc : Certifies pin v F h) : Reports pin p v F h :=
  ⟨h,Tint.refl,hc⟩

theorem Reports.checked (hc : Reports pin p v F h) [_root_.Group Γ] (σ : C × Bool → Γ)
    (hp : Fintype.card D < ringChar k) (ha : ∀ c, Marked (F c) (p c))
    (hm : Realizes v h f d) (hu : Physical.profiles pin p f d) :
    Physical.Replay (Regular.pinUp pin σ) (Regular.labels p Γ)
      (Regular.formats F Γ) (Regular.copies Γ f) := by
  obtain ⟨_,hz,hd⟩ := hc
  intro g hg w hw hs
  rintro ⟨t,c⟩
  have hh := hd _ (hz.readable hm hu hg hw hs) c
  let a := pin.symm (c,false)
  let y := (σ (c,false))⁻¹ * t
  have he : lift pin σ g w y a = frames g w (t,c) := by
    simp only [lift,y,a,Equiv.apply_symm_apply,mul_inv_cancel_left]
    rfl
  have hb : InBlocks (p c) (lift pin σ g w y a).g := by rw [he]; exact hg (t,c)
  have u := display_found v hp (ha c) hh y hb
  rw [show pin.symm (c,false) = a from rfl,he] at u
  exact u

end Holant.Channel.Filtration.ReplayOp
