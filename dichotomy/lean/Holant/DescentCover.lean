import Holant.DescentMass

/-! A bounded grading certificate, with separate zero-extension weights. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Regular
open Module Physical Transport
open scoped Classical
variable {C W D K L : Type} {I : W → Type} [Field K] [Field L] [∀ v, Fintype (I v)]
    {E : C → Type} [∀ a, NormedAddCommGroup (E a)]
    [∀ a, InnerProductSpace ℝ (E a)] [∀ a, FiniteDimensional ℝ (E a)]
    {pin : (Σ v, I v) ≃ C × Bool} {p q : C → D → D} {f : Input K D I}
    {S : Transport.System E} {r : ∀ c, D → E c} [Fintype D] [Fintype C]
    {n : ℕ}

def Covered (pin : (Σ v, I v) ≃ C × Bool) (p : C → D → D) (f : Input K D I) (n : ℕ) :=
  ∃ (Γ : Type) (_ : _root_.Group Γ) (_ : Fintype Γ) (σ : C × Bool → Γ),
    Fintype.card Γ = n ∧ Graded (pinUp pin σ) (labels p Γ) (copies Γ f)

omit [Fintype D] [Fintype C] in
theorem Covered.restrict (h : Covered pin p f n) {g : Input L D I}
    (hsub : ∀ v t, g v t ≠ 0 → f v t ≠ 0) : Covered pin p g n := by
  obtain ⟨Γ,gs,fs,σ,hc,hg⟩ := h
  exact ⟨Γ,gs,fs,σ,hc,Regular.restrict hg (fun v t => hsub v.2 t)⟩

theorem Covered.refine (h : Covered pin p f n) (w : C → D → ℝ)
    (hw : Fixed pin f w) (he : Physical.Refines p q w) : Covered pin q f n := by
  obtain ⟨Γ,gs,fs,σ,hc,z,hz,hf⟩ := h
  let u := fun (c : Γ × C) => w c.2
  have hu : Fixed (pinUp pin σ) (copies Γ f) u := fun v t ht => hw v.2 t ht
  have hq : Physical.Refines (labels p Γ) (labels q Γ) u := fun a => he a.2
  obtain ⟨a,ha⟩ := separate_refinement _ hz hq
  refine ⟨Γ,gs,fs,σ,hc,_,ha,fun v t ht => ?_⟩
  rw [degree_add _ z (fun c i => a * u c i),degree_scale,hf v t ht,hu v t ht]
  simp

theorem Transports.covered (h : Transports pin p f S r)
    {k d : ℕ} (hk : ∀ v, Fintype.card (I v) ≤ k)
    (hd : ∀ c, finrank ℝ (E c) ≤ d) :
    Covered pin p f (max 2 k * (Fintype.card D * d)).factorial := h.cover hk hd

variable [Fintype W] [DecidableEq C] [DecidableEq D] [∀ v, DecidableEq (I v)]

def Tested (pin : (Σ v, I v) ≃ C × Bool) (p : C → D → D) (f : Input K D I) (n : ℕ) :=
  ∀ {Γ : Type} [_root_.Group Γ] [Fintype Γ] [DecidableEq Γ] (σ : C × Bool → Γ),
    Fintype.card Γ = n → Semistable (pinUp pin σ) (labels p Γ) (copies Γ f)

def Split (pin : (Σ v, I v) ≃ C × Bool) (p : C → D → D) (f : Input K D I) (n : ℕ) :=
  ∀ {Γ : Type} [_root_.Group Γ] [Fintype Γ] [DecidableEq Γ] (σ : C × Bool → Γ),
    Fintype.card Γ = n → TraceSplits (pinUp pin σ) (labels p Γ) (copies Γ f)

theorem Covered.live (h : Covered pin p f n) (μ : MatchedFlow pin p f)
    (hy : Tested pin p f n) : ¬ Packed.Step (Physical.pack pin f) 0 := by
  obtain ⟨Γ,_,_,σ,e,hg⟩ := h
  intro hz
  have hx := Packed.copy_null (Packed.Cover.regular σ) hz
  rw [Packed.Cover.copy_pack σ pin (pinUp pin σ) f (fun _ _ _ => rfl)] at hx
  exact (massUp pin p σ μ).live _ _ (hy σ e) hg hx

theorem Covered.closed {m : ℕ} [CharP K m] (h : Covered pin p f n)
    (hm : n.Coprime m) (μ : MatchedFlow pin p f) (hy : Tested pin p f n)
    (ht : Split pin p f n) : Packed.Closed (Physical.pack pin f) := by
  obtain ⟨Γ,_,_,σ,e,hg⟩ := h
  exact Regular.closed pin p σ (e.symm ▸ hm) μ hg (hy σ e) (ht σ e)

end Holant.Channel.Filtration.Regular
