import Holant.DescentBundle

/-! The zero face of the priced array and its exact reduction. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Descent

open Finset
open scoped Classical
variable {k : Type} [Field k]
open Channel.Filtration Physical Weight
variable {C W D : Type} {I A : W → Type}
variable {v : Place k} {P : Pattern C D I A} {ℓ : C → D → D}
    [Fintype W] [Fintype C] [Fintype D] [∀ u, Fintype (I u)] [∀ u, Fintype (A u)]
    {L : C → Submodule ℚ (D → ℚ)} {s : (Σ u,A u) → ℚ} (H : P.Selection L s)
    {p : ℕ} {f : Input ℂ D I} {g : Input v.A D I}

variable [CharP k p] (h : Model v p P ℓ s f g) (hp : p.Prime)
include h hp
omit [Fintype C] [Fintype D] in
theorem Model.entry (u : W) (r : I u → D) :
    ∃ y : v.A, (y : ℂ) = offset P.pin ℓ H.price p H.a H.level f u r ∧
      v.reduce y = v.reduce (face ℓ H g u r) := by
  rcases h.form u r with ⟨hg,hf⟩|⟨x,hx,hf⟩
  · exact ⟨0,by simp [offset,hf],by simp [face,hg]⟩
  let t : Σ u, A u := ⟨u,x⟩
  let q := s t + (H.a u + P.delta H.price t) - H.level
  have hq : 0 ≤ q := sub_nonneg.mpr (H.nonneg t)
  have he : q = 0 ↔ keep H u (kind P.pin ℓ u r) := by
    rw [hx]
    exact (sub_eq_zero.trans (H.active t)).trans (H.edgewise u x)
  have hw : v.Has p (power p q) q := rfl
  let a : v.A := ⟨_,(hw.integral hp).mpr hq⟩
  refine ⟨a * g u r,?_,?_⟩
  · change power p q * (g u r : ℂ) = _
    rw [offset,hf,charge_eq ℓ H.price P u r x hx,← mul_assoc,← power_add]
    congr 2
    unfold q t
    ring
  rcases hq.eq_or_lt with eq | lt
  · have ha : a = 1 := Subtype.ext (show power p q = 1 by rw [← eq,power_zero])
    rw [ha,one_mul,face,ite_eq_left (he.mp eq.symm)]
  have ha : v.reduce a = 0 := (Place.Has.vanishes hp hw).mpr lt
  rw [map_mul,ha,zero_mul,face,ite_eq_right (mt he.mpr lt.ne'),map_zero]

theorem Model.integral [DecidableEq C] [DecidableEq D] (u : P.Selection L s) :
    ∃ Y : Packed.Tensor v.A C D,
      Packed.Orbit (pack P.pin f) (power p (Fintype.card W * u.level) • (v.A.subtype ∘ Y)) ∧
      v.reduce ∘ Y = v.reduce ∘ bundle v P.pin (face ℓ u g) := by
  choose y hy hr using h.entry u hp
  refine ⟨bundle v P.pin y,?_,?_⟩
  · rw [bundle_generic,show complexify v y =
        offset P.pin ℓ u.price p u.a u.level f from funext fun j => funext (hy j)]
    exact offset_action _ _ _ _ u.centered _ _
  rw [bundle_special,bundle_special]
  exact congrArg (pack P.pin) (funext fun j => funext (hr j))

end Holant.Descent
