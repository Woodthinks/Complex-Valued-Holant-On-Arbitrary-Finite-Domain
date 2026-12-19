import Holant.DescentInitial

/-!
# Removing the price by an invertible edge change

At zero total level the surviving integral array, viewed in characteristic
zero, is in the orbit of the old array with precisely the lost labels
removed. No availability of negative exponents is required here.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Descent

open Channel.Filtration Physical Weight
open scoped Classical

variable {k : Type} [Field k] {C W D : Type} {I A : W → Type}
  {v : Place k} {P : Pattern C D I A} (ℓ : C → D → D)
  [Fintype W] [Fintype C] [Fintype D] [∀ u,Fintype (I u)] [∀ u,Fintype (A u)]
  {L : C → Submodule ℚ (D → ℚ)} {s : (Σ u,A u) → ℚ} (H : P.Selection L s)
  {p : ℕ} {f : Input ℂ D I} {g : Input v.A D I}

def masked (f : Input ℂ D I) : Input ℂ D I :=
  fun u r => if keep H u (kind P.pin ℓ u r) then f u r else 0

variable {ℓ}

omit [Fintype C] [Fintype D] in
theorem Model.face_offset (h : Model v p P ℓ s f g) :
    complexify v (face ℓ H g) = offset P.pin ℓ H.price p H.a H.level (masked ℓ H f) := by
  funext u r
  by_cases hk : keep H u (kind P.pin ℓ u r)
  · rw [complexify,face,ite_eq_left hk,offset,masked,ite_eq_left hk]
    rcases h.form u r with ⟨hg,hf⟩|⟨x,hx,hf⟩
    · simp [hg,hf]
    rw [hx] at hk
    have he : s ⟨u,x⟩ + (H.a u + P.delta H.price ⟨u,x⟩) = H.level :=
      (H.active _).mpr ((H.edgewise u x).mpr hk)
    rw [hf,charge_eq ℓ H.price P u r x hx,← mul_assoc,← power_add,
      show H.a u + P.delta H.price ⟨u,x⟩ - H.level + s ⟨u,x⟩ = 0 from by linarith,
      power_zero,one_mul]
  simp [masked,offset,complexify,face,hk]

theorem Model.face_orbit [DecidableEq C] [DecidableEq D] (h : Model v p P ℓ s f g)
    (hz : H.level = 0) :
    Packed.Orbit (pack P.pin (complexify v (face ℓ H g))) (pack P.pin (masked ℓ H f)) := by
  have he := offset_action P.pin ℓ H.price p H.centered H.level (masked ℓ H f)
  rw [← h.face_offset H,hz,mul_zero,power_zero,one_smul] at he
  exact he.symm

end Holant.Descent