import Holant.ChannelFlagTwistRead
import Holant.ChannelFlagRetainedRotate
import Holant.Sandwich

/-! Uniformity after a scaled unitary change and relabelling of all coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Rigid
open Matrix Finset Controlled Gauge Pauli.Change
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {X Y : I → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Fintype (Y i)]
    [∀ i, DecidableEq (Y i)] (F : ∀ i,Rot (X i))

def changes : Axes.Changes ℂ X := fun i =>
  ⟨(F i).val,(F i).valᴴ,rot_right (F i),rot_left (F i)⟩

theorem opposite_star (f : Word X → ℂ) :
    opposite (changes F) (star f) = star (kron (fun i => (F i).val) *ᵥ f) := by
  change star f ᵥ* kron (fun i => (F i).valᴴ) = _
  rw [← kron_star]
  ext x
  simp only [vecMul,mulVec,dotProduct,Pi.star_apply,star_sum,star_mul,conjTranspose_apply]

theorem Uniform.rotary {f : Word X → ℂ} {m : ℂ} (h : Uniform f (m • star f))
    {c : ℂ} (hc : c ≠ 0) :
    Uniform (c • (kron (fun i => (F i).val) *ᵥ f))
      (star (c • (kron (fun i => (F i).val) *ᵥ f))) := by
  have hm : m ≠ 0 := by
    intro he
    exact h.mass (by rw [he,zero_smul,zero_dotProduct])
  have h₁ := h.scale one_ne_zero (inv_ne_zero hm)
  rw [one_smul,inv_smul_smul₀ hm] at h₁
  have h₂ := h₁.change (changes F)
  rw [opposite_star] at h₂
  rw [star_smul]
  exact h₂.scale hc (star_ne_zero.mpr hc)

theorem Uniform.rotary_relabel {f : Word X → ℂ} {m : ℂ} (h : Uniform f (m • star f))
    {c : ℂ} (hc : c ≠ 0) (e : ∀ i,X i ≃ Y i) {g : Word Y → ℂ}
    (hg : ∀ x,g (Equiv.piCongrRight e x) = c * (kron (fun i => (F i).val) *ᵥ f) x) :
    Uniform g (star g) :=
  (h.rotary F hc).relabel e hg (fun x => congrArg star (hg x))

end Holant.Channel.Filtration.Rigid
