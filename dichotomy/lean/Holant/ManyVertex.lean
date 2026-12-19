import Holant.ManyPort
import Holant.ManyPartial

/-! Local incidence involution and rescaling of vertex densities. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many.Local
open Cook.Directed Matrix Pauli
variable {C D W : Type} {I : W → Type} (pin : (Σ v, I v) ≃ C × Bool)

def other : Equiv.Perm (Σ v, I v) :=
  pin.trans ((show Equiv.Perm (C × Bool) from
    ⟨opposite,opposite,by simp [Function.LeftInverse,opposite],
      by simp [Function.RightInverse,Function.LeftInverse,opposite]⟩).trans pin.symm)

theorem apply_other (i) : pin (other pin i) = opposite (pin i) :=
  pin.apply_symm_apply _

theorem other_invol : Function.Involutive (other pin) := by
  intro i
  apply pin.injective
  simp [apply_other,opposite]

theorem other_free (i) : other pin i ≠ i := by
  intro e
  have he := apply_other pin i
  rw [e] at he
  have h := congrArg Prod.snd he
  change (pin i).2 = !(pin i).2 at h
  revert h
  cases (pin i).2 <;> simp

variable [Fintype W] [DecidableEq W] [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {pin} {T : Op C D} (p : ProductForm pin T)

theorem ProductForm.available (hn : T ≠ 0) (H : Physical (start T)) (v) :
    Assembly.Available (fun i => spot D (pin ⟨v,i⟩)) (start T) (p.ket v) := by
  obtain ⟨c,hc,he⟩ := p.block hn v
  exact Select.local_of_product (spot D) (vpin pin v) (flat_available H) hc he

theorem ProductForm.rho (hn : T ≠ 0) (i : Σ v, I v) :
    ∃ c : ℂ, c ≠ 0 ∧ Select.rho (flat T) (pin i) =
      c • marginal I (fun _ => D) p.ket i := by
  obtain ⟨c,hc,he⟩ := p.block hn i.1
  exact ⟨c,hc,Select.rho_of_block (vpin pin i.1) he i.2⟩

end Holant.Many.Local
