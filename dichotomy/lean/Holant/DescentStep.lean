import Holant.DescentCover
import Holant.DescentTuple
import Holant.DescentInitial
import Holant.DescentLevel

/-!
# The live step of integral descent

Local tuple semistability passes through deletion. The common level must
be zero by applying the two opposite reductions to a common scaling.
Only the case with no deletion needs a proof of simultaneous splitting.
-/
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

open Regular
variable [DecidableEq C] [DecidableEq D] [∀ u, DecidableEq (I u)]
    {n : ℕ} {X : Packed.Tensor v.A C D} {Z : Packed.Tensor k C D}

omit [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D] [∀ u, DecidableEq (I u)] in
theorem same (h : Model v p P ℓ s f g) (ha : ∀ u x, keep H u (P.tuple u x)) :
    face ℓ H g = g := by
  funext u r
  rw [face]
  rcases h.form u r with ⟨hg,_⟩|⟨x,hx,_⟩
  · simp [hg]
  rw [hx,ite_eq_left (ha u x)]

omit [DecidableEq C] [Fintype C] in
theorem tested (t : Tested P.pin ℓ (reduce v g) n) :
    Tested P.pin ℓ (reduce v (face ℓ H g)) n := by
  intro Γ _ _ _ σ he
  apply (t σ he).multiple (a := fun u r => if keep H u.2 r then 1 else 0)
  intro u r
  change v.reduce (face ℓ H g u.2 r) =
    (if keep H u.2 (kind P.pin ℓ u.2 r) then 1 else 0) * v.reduce (g u.2 r)
  by_cases h : keep H u.2 (kind P.pin ℓ u.2 r) <;> simp [face,h]

variable [IsAlgClosed k] [CharP k p] [Nonempty W]

theorem Model.advance (h : Model v p P ℓ s f g) (hp : p.Prime)
    (hx : Fibre v X Z) (he : Packed.Specializes (v.A.subtype ∘ X) (pack P.pin f))
    (hc : Covered P.pin ℓ f n) (ht : Tested P.pin ℓ (reduce v g) n) :
    H.level = 0 ∧ Fibre v (bundle v P.pin (face ℓ H g)) Z := by
  obtain ⟨Y,ho,hy⟩ := h.integral hp H
  have hk : ¬ Packed.Step (v.reduce ∘ Y) 0 := by
    rw [hy,bundle_special]
    exact (hc.restrict (h.subordinate H)).live (H.matched _ _ (h.support H)) (tested H ht)
  obtain ⟨hz,hY⟩ := hx.level hp (he.trans ho.near) hk
  exact ⟨(mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    hY.change hy⟩

omit [IsAlgClosed k] [Nonempty W] in
theorem Model.finish (h : Model v p P ℓ s f g)
    (hn : n.Coprime p) (hx : Fibre v (bundle v P.pin (face ℓ H g)) Z)
    (hc : Covered P.pin ℓ f n) (ht : Tested P.pin ℓ (reduce v g) n)
    (hs : Split P.pin ℓ (reduce v g) n) (ha : ∀ u x, keep H u (P.tuple u x)) :
    Packed.Orbit Z (pack P.pin (reduce v g)) := by
  have e := same H h ha
  have hc' := (hc.restrict (h.subordinate H)).closed hn
    (H.matched _ _ (h.support H)) (tested H ht) (by rw [e]; exact hs)
  rw [← e]
  rw [← bundle_special] at hc' ⊢
  exact hx.identify hc'

end Holant.Descent
