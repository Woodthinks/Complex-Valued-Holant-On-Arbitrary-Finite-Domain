import Holant.ChannelFlagSaturatedChart

/-! A separate phase on each complete block preserves the projections and
exchange operators read by the saturated observer. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Holant.Channel.Filtration.ReplayOp.Spin
open Matrix Pauli Cook.Directed Controlled Holant.Channel
open scoped Classical Kronecker

section Phase

variable {D X I : Type} [Fintype D] [Fintype X]
  [Fintype I] [DecidableEq I] {T : I → Type}
  [∀ i,Fintype (T i)] [∀ i,DecidableEq (T i)] [∀ i,Nonempty (T i)]

omit [Fintype D] in
theorem support_phase (M : Matrix D X ℂ) {c : ℂ} (hc : star c * c = 1) :
    (c • M) * (c • M)ᴴ = M * Mᴴ := by
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm c,hc,one_smul]

omit [Fintype D] [Fintype X] [∀ i,Nonempty (T i)] in
theorem exchange_phase (M : Matrix D (Change.Config T) ℂ) {c : ℂ} (hc : star c * c = 1)
    (s : Finset I) : Slot.exchange (c • M) s = Slot.exchange M s := by
  rw [Slot.exchange,Slot.exchange,Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,
    expand,expand,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,star_mul,mul_comm (c*c),mul_mul_mul_comm,hc,one_mul,one_smul]

end Phase

variable {C D V k Z H : Type} {I : V → Type} [Field k]
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Nonempty D]
  [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)] [Fintype H] [DecidableEq H]
  {v : Descent.Place k} {pin : (Σ u,I u) ≃ C × Bool} {f h : Physical.Input ℂ D I}
  {G : Bundle H} {S : Set (Gate G D)} {N : Sites S I (fun _ => D)}
  {W : N.Selection} {p : C → D → D} {n : ℕ} {L : Set ℂ}
  {U : Z → (Σ u,I u) → Matrix D D ℂ} {U₀ : (Σ u,I u) → Matrix D D ℂ}

theorem certifies_saturated_of_blocks (z₀ : Z) (B : PlacementData W pin U₀ p)
    (hw : W.Scanned (N.observers f n L (position D)) (position D))
    (hs : ∀ q,pin (N.σ q) = ((pin q).1,!(pin q).2))
    (hr : ∀ q,N.e q = Equiv.refl D)
    (hz : Spectra.Good (Good v) (Mass.scan n L))
    (hu : ∀ z q,(U z q)ᴴ * U z q = 1)
    (hd : ∀ a b,pin b = ((pin a).1,!(pin a).2) → ∀ z,∃ t,U z b = (U t a)ᴴᵀ)
    (hx : ∀ u (i : I u) z,∃ t,U t ⟨u,i⟩ = U z ⟨u,i⟩ ∧
      ∃ c : ℂ,star c * c = 1 ∧ M (U t) u *ᵥ f u = c • h u)
    (hgauge : ∀ c (j : W.J (pin.symm (c,false))), ∃ a : ℂ,star a * a = 1 ∧
      U z₀ (pin.symm (c,false)) * (W.item (pin.symm (c,false))).L.V j =
        a • (U₀ (pin.symm (c,false)) * (W.item (pin.symm (c,false))).L.V j)) :
    Certifies pin v (fun c => (B c).data) h := by
  cases Subsingleton.elim (fun a b : V => Classical.propDecidable (a = b)) ‹DecidableEq V›
  intro A ha c
  let q := pin.symm (c,false)
  have test := readable_saturated (f := f) (fun z => pure (hu z)) ha
    (fun u i z => by
      obtain ⟨t,ht,r⟩ := hx u i z
      exact ⟨t,View.ext (fun x y => congrFun (congrFun ht x) y) (fun _ => rfl),r⟩)
    (fun a b he z => by
      obtain ⟨t,ht⟩ := hd a b he z
      exact ⟨t,View.ext (fun x y => congrFun (congrFun ht x) y)
        (fun _ => (neg_zero : -(0 : ℝ) = 0).symm)⟩)
  obtain ⟨hp,hg⟩ := hw.readable hs hr hz test q
  obtain ⟨h₁,h₂⟩ := read_grid (hu z₀) (L := (W.item q).L) q
    (W.item q).panel.sectors (fun j => reads_one _ (hp j) z₀)
    (fun i => reads_two _ (hg {i}) z₀)
  apply PartialGrid.display_aligned _ _ _ _ (ha.full _) (B c).fits
  · intro j
    obtain ⟨a,ha,he⟩ := hgauge c j
    have hh := h₁ j
    rw [he,support_phase _ ha] at hh
    exact hh
  · intro j i
    obtain ⟨a,ha,he⟩ := hgauge c j
    have hh := h₂ j i
    rw [he,exchange_phase _ ha] at hh
    exact hh
  exact fun T hT => (ha.retained _ T hT).2

end Holant.Channel.Filtration.ReplayOp.Spin

namespace Holant.Many.Restart.ChartEntry
open Matrix Finset Pauli Cook.Directed Gauge
open Channel.Filtration Channel.Filtration.ReplayOp
open Channel.Filtration.Physical (Input kind)
open Descent
open scoped Classical

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)] {v : Place k}
  {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {p b : ℕ} {M : Finset ℂ} (m : ChartEntry d p b M)
  {S : d.sites.Selection} {U₀ : (Σ u,I u) → Matrix D D ℂ}

theorem reports_saturated_gauged (B : Spin.PlacementData S pin U₀ (m.r.refined pin))
    (w t : ∀ u, Channel.Filtration.Local.Directions (m.r.localDirections u))
    {n : ℕ} {Z : Set ℂ}
    (hr : S.Scanned (d.sites.observers (fun u => m.r.expanded (w u)) n Z (ReplayOp.position D))
      (ReplayOp.position D))
    (hz : Spectra.Good (Good v) (Mass.scan n Z))
    (a : Input ℂ D I)
    (hg : ∀ u l,Good v (a u l) ∧ Good v (star (a u l)))
    (he : ∀ u x, Local.act pin m.u (d.sites.pad (m.r.coordinatesAt w t)) u x =
      a u (kind pin (m.r.refined pin) u x) * complexify v m.h u x)
    (hU : ∀ c (j : S.J (pin.symm (c,false))), ∃ a : ℂ,star a * a = 1 ∧
      m.columns (pin.symm (c,false)) * (S.item (pin.symm (c,false))).L.V j =
        a • (U₀ (pin.symm (c,false)) * (S.item (pin.symm (c,false))).L.V j)) :
    Reports pin (m.r.refined pin) v (fun c => (B c).data) (complexify v m.h) := by
  obtain ⟨U,hu,hd,hcols,hx⟩ := m.r.spin_chart pin w t rfl (fun _ => rfl) m.u m.unitary
  refine ⟨_,Tint.of_units a hg he,?_⟩
  refine Spin.certifies_saturated_of_blocks (U := m.r.varying U) 0 B hr
    (fun q => Local.apply_other pin q) (fun _ => rfl) hz (m.r.varying_iso U hu) ?_ ?_ ?_
  · intro a b e z
    have hb : b = d.sites.σ a := pin.injective (e.trans (Local.apply_other pin a).symm)
    subst b
    exact m.r.varying_dual U (fun _ => rfl) a (hd a _ e) z
  · intro u i z
    rw [← hx u]
    exact m.r.varying_shift U (t u) (w u) i z
  · intro c j
    rw [m.r.varying_zero,← m.columns_eq hcols _ (S.item _) j]
    exact hU c j

end Holant.Many.Restart.ChartEntry
