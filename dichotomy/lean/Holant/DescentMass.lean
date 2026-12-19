import Holant.DescentGrade
import Holant.TransportClosed

/-! A surviving flow supplies a nonzero coefficient of maximal weight on a cover. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
open Module Finset Physical
open scoped Classical
variable {K D C W : Type} {I : W → Type} [Field K] [Fintype D] [DecidableEq D]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)] [Fintype W] [Fintype C] [DecidableEq C]
  (pin : (Σ v, I v) ≃ C × Bool) (p : C → D → D) {f : Input K D I}

theorem Physical.MatchedFlow.live (μ : MatchedFlow pin p f) (hm : Semistable pin p f)
    (h : Graded pin p f) : ¬ Packed.Step (pack pin f) 0 := by
  apply Packed.graded_live (pack_graded pin p h)
  intro g hg w hs
  have hn : pack pin (Many.Local.act pin g f) ≠ 0 := by
    rw [pack_act]
    exact Packed.act_ne g (μ.active_pack pin p)
  rw [← pack_act] at hs ⊢
  obtain ⟨b,hv,hs'⟩ := peak_exists pin hn hs
  obtain ⟨he,_⟩ := μ.means pin p hm hg hs' hv
  choose r hr hw using fun v => (hv v).1
  let x := (layout pin D).symm r
  have hx : Packed.weight w x = 0 := by
    rw [sum_weight pin,show layout pin D x = r from Equiv.apply_symm_apply _ _]
    exact (sum_congr rfl fun v _ => hw v).trans he
  refine Function.ne_iff.mpr ⟨x,?_⟩
  rw [Packed.grade,ite_eq_left hx,Pi.zero_apply,pack,
    show layout pin D x = r from Equiv.apply_symm_apply _ _]
  exact prod_ne_zero_iff.mpr fun v _ => hr v

namespace Regular
open Transport
variable {pin p} {L : Type} [Field L]
    {E : C → Type} [∀ a, NormedAddCommGroup (E a)]
    [∀ a, InnerProductSpace ℝ (E a)] [∀ a, FiniteDimensional ℝ (E a)]
    {S : Transport.System E} {r : ∀ c, D → E c}

theorem Transports.live (h : Transports pin p f S r)
    {k d : ℕ} (hk : ∀ v, Fintype.card (I v) ≤ k)
    (hd : ∀ c, finrank ℝ (E c) ≤ d)
    {g : Input L D I} (sub : ∀ v t, g v t ≠ 0 → f v t ≠ 0) (μ : MatchedFlow pin p g)
    (hy : ∀ {Γ : Type} [_root_.Group Γ] [Fintype Γ] [DecidableEq Γ] (σ : C × Bool → Γ),
      Fintype.card Γ = (max 2 k * (Fintype.card D * d)).factorial →
      Semistable (pinUp pin σ) (Regular.labels p Γ) (copies Γ g)) :
    ¬ Packed.Step (Physical.pack pin g) 0 := by
  obtain ⟨Γ,_,_,σ,e,hg⟩ := h.cover hk hd
  intro hz
  have hx := Packed.copy_null (Packed.Cover.regular σ) hz
  rw [Packed.Cover.copy_pack σ pin (pinUp pin σ) g (fun _ _ _ => rfl)] at hx
  exact (massUp pin p σ μ).live _ _ (hy σ e) (restrict hg (fun v t => sub v.2 t)) hx

end Regular
end Holant.Channel.Filtration
