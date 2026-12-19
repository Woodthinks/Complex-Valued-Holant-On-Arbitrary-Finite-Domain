import Holant.ChannelFlagScanLicense
import Holant.ChannelFlagScanReduce
import Holant.ChannelFlagScanMark
import Holant.ChannelFlagPhysicalClosed

/-!
# Closedness from complex replay certificates

The certificate lives on the base graph. It describes which complex
coordinate projections and exchanges can be replayed at every local
step. No residue flags or choices of sheets appear in that statement.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace ReplayOp

open Matrix Finset Controlled Link
open scoped Classical

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]


open Holant.Cook.Directed Holant.Pauli Holant.Descent

variable {C D W Γ : Type} {I : W → Type} [Fintype C] [DecidableEq C] [Fintype D]
    [DecidableEq D] [Fintype W] [DecidableEq W]
    [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
    [_root_.Group Γ] (pin : (Σ u, I u) ≃ C × Bool) (σ : C × Bool → Γ)
    (v : Place K) (g : Physical.Group K (Γ × C) D) (w : Γ × C → D → ℝ)

variable {g w} {p : C → D → D} {f d : Physical.Input K D I}
    {h : Physical.Input ℂ D I} (F : C → Format D)

structure Display {J : Type} (A : Replay.Audience J D)
    (P : Placement J D D) (F : Format D) : Prop where
  projections : ∀ b, A.single P (extend (F.slot b) 1)
  exchanges : ∀ b i, A.double P (gate (F.slot b) i ℂ)

def Certifies (h : Physical.Input ℂ D I) : Prop :=
  ∀ A, Readable pin v h A → ∀ c,
    Display A (position D (pin.symm (c,false))) (F c)

def Marked (F : Format D) (p : D → D) :=
  ∀ b, Additive (F.slot b) p (F.mark b)

omit [Fintype C] [DecidableEq C] [Fintype W] [DecidableEq W] [∀ u, Fintype (I u)]
    [∀ u, DecidableEq (I u)] in
theorem display_found {J : Type} [Fintype J] [DecidableEq J] {L : Type}
    {A : L → J → View K D} {c : J} {B : Format D} {q : D → D}
    (hp : Fintype.card D < ringChar K) (ha : Marked B q)
    (h : Display (audience v A) (position D c) B) (s : L)
    (hg : InBlocks q (A s c).g) : B.Found (A s c).g (A s c).w := by
  intro b
  let _ : Nonempty (Axes.Word (B.X b)) := ⟨fun i => Classical.choice (B.nx b i)⟩
  have h₀ := (single_iff v A _ _).mp (h.projections b) s
  apply scan (B.slot b) q (B.mark b) (ha b) hp hg (h₀.reduces (red_project _))
  intro i
  have he := (double_iff v A _ _).mp (h.exchanges b i) s
  exact he.reduces (red_gate _ _)

omit [Fintype C] [DecidableEq C] in
theorem checked (hp : Fintype.card D < ringChar K) (ha : ∀ c, Marked (F c) (p c))
    (hm : Realizes v h f d) (hu : Physical.profiles pin p f d)
    (hc : Certifies pin v F h) :
    Physical.Replay (Regular.pinUp pin σ) (Regular.labels p Γ)
      (Regular.formats F Γ) (Regular.copies Γ f) := by
  intro g hg w hw hs
  rintro ⟨t,c⟩
  have hh := hc _ (readable pin σ v hm hu hg hw hs) c
  let a := pin.symm (c,false)
  let y := (σ (c,false))⁻¹ * t
  have he : lift pin σ g w y a = frames g w (t,c) := by
    simp only [lift,y,a,Equiv.apply_symm_apply,mul_inv_cancel_left]
    rfl
  have hb : InBlocks (p c) (lift pin σ g w y a).g := by rw [he]; exact hg (t,c)
  have u := display_found v hp (ha c) hh y hb
  rw [show pin.symm (c,false) = a from rfl,he] at u
  exact u

variable [Fintype Γ] [DecidableEq Γ]

theorem closed {q N : ℕ} [CharP K q] (hq : (Fintype.card Γ).Coprime q)
    (hp : max (Fintype.card D) N < ringChar K)
    (S : Physical.Surveys pin F f d)
    (μ : Physical.MatchedFlow pin p f)
    (hg : Physical.Graded (Regular.pinUp pin σ) (Regular.labels p Γ) (Regular.copies Γ f))
    (hr : ∀ c, (F c).Refines (p c))
    (ha : ∀ c, Marked (F c) (p c))
    (hm : Realizes v h f d) (hu : Physical.profiles pin p f d)
    (hc : Certifies pin v F h)
    (hb : Link.Form.Budget (Physical.combined pin F S) N) :
    Packed.Closed (Physical.pack pin f) :=
  Regular.physical_closed pin p F σ S hq (max_lt_iff.mp hp).2 μ hg hr hu
    (checked pin σ v F (max_lt_iff.mp hp).1 ha hm hu hc) hb


end ReplayOp
end Holant.Channel.Filtration