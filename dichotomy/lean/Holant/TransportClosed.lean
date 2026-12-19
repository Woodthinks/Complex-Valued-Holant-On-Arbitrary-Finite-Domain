import Holant.TransportWeights
import Holant.ChannelFlagRegular
import Mathlib.Data.Nat.Prime.Factorial

/-! A grading survives all specializations that only remove supported entries. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Regular
open Module Physical Transport
open scoped Classical

variable {C W D K L : Type} {I : W → Type} [Field K] [Field L] [∀ v, Fintype (I v)]
    {E : C → Type} [∀ a, NormedAddCommGroup (E a)]
    [∀ a, InnerProductSpace ℝ (E a)] [∀ a, FiniteDimensional ℝ (E a)]
    {pin : (Σ v, I v) ≃ C × Bool} {p : C → D → D} {f : Input K D I}
    {S : Transport.System E} {r : ∀ c, D → E c}

theorem restrict {g : Input L D I} (h : Graded pin p f)
    (hsub : ∀ v t, g v t ≠ 0 → f v t ≠ 0) : Graded pin p g := by
  obtain ⟨z,hz,he⟩ := h
  exact ⟨z,hz,fun v t ht => he v t (hsub v t ht)⟩

variable [Fintype W] [Fintype C] [Fintype D] [DecidableEq C]
  [DecidableEq D] [∀ v, DecidableEq (I v)] {q : ℕ} [CharP L q]

theorem Transports.closed (h : Transports pin p f S r)
    {k d : ℕ} (hk : ∀ v, Fintype.card (I v) ≤ k)
    (hd : ∀ c, finrank ℝ (E c) ≤ d)
    (hp : q.Prime) (hq : max 2 k * (Fintype.card D * d) < q)
    {g : Input L D I} (sub : ∀ v t, g v t ≠ 0 → f v t ≠ 0) (μ : MatchedFlow pin p g)
    (hy : ∀ {Γ : Type} [_root_.Group Γ] [Fintype Γ] [DecidableEq Γ] (σ : C × Bool → Γ),
      Fintype.card Γ = (max 2 k * (Fintype.card D * d)).factorial →
      Semistable (pinUp pin σ) (Regular.labels p Γ) (copies Γ g) ∧
      TraceSplits (pinUp pin σ) (Regular.labels p Γ) (copies Γ g)) :
    Packed.Closed (Physical.pack pin g) := by
  obtain ⟨Γ,_,_,σ,e,hg⟩ := h.cover hk hd
  obtain ⟨hm,ht⟩ := hy σ e
  have hc : (Fintype.card Γ).Coprime q := by
    rw [e]
    exact (hp.coprime_factorial_of_lt hq).symm
  exact Regular.closed pin p σ hc μ (restrict hg (fun v t => sub v.2 t)) hm ht

end Holant.Channel.Filtration.Regular
