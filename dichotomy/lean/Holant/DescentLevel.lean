import Holant.DescentFibre

/-! A live closed representative forces the common price level to vanish. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Descent

open Finset
open scoped Classical
variable {k : Type} [Field k]

open Channel.Filtration Packed
variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {v : Place k} {Z : Tensor k C D}

variable [IsAlgClosed k] {p : ℕ} [CharP k p] {X Y : Tensor v.A C D}

theorem Fibre.level (h : Fibre v X Z) (hp : p.Prime) {q : ℚ}
    (e : Packed.Specializes (v.A.subtype ∘ X) (power p q • (v.A.subtype ∘ Y)))
    (hn : ¬ Step (v.reduce ∘ Y) 0) :
    q = 0 ∧ Fibre v Y Z := by
  rcases lt_trichotomy q 0 with hq|hq|hq
  · have hw : v.Has p (power p (-q)) (-q) := rfl
    let a : v.A := ⟨power p (-q),(hw.integral hp).mpr (neg_nonneg.mpr hq.le)⟩
    have ha : v.reduce a = 0 := (Place.Has.vanishes hp hw).mpr (neg_pos.mpr hq)
    have ht := e.scale (power p (-q))
    rw [smul_smul,← power_add,neg_add_cancel,power_zero,one_smul] at ht
    exact False.elim (not_null (X := a • X) ht (kill X ha) hn)
  · rw [hq,power_zero,one_smul] at e
    exact ⟨hq,h.transfer e⟩
  have hw : v.Has p (power p q) q := rfl
  let a : v.A := ⟨power p q,(hw.integral hp).mpr hq.le⟩
  have ha : v.reduce a = 0 := (Place.Has.vanishes hp hw).mpr hq
  exact False.elim ((h.transfer (Y := a • Y) e).nonzero (kill Y ha))

end Holant.Descent
