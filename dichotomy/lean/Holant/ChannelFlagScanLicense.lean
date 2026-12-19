import Holant.ChannelFlagScanCover
import Holant.ChannelFlagScanFullSwap

/-!
# Local replay licenses

A vertex receives the rank-one outer product of its local tensor.
It may rescale a test by a unit and subtract intermediate answers.
The conditions refer to a single replay system at a time, even for
graphs with loops.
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
    {h : Physical.Input ℂ D I}

structure Arithmetic (T : Replay.System C D) : Prop where
  inv : ∀ z, T.Good z → T.Good z⁻¹
  scale : ∀ {X : Type} {P : Placement C D X} {B : Op ℂ X} {z : ℂ},
    T.Good z → T.Has P B → T.Has P (z • B)
  sub : ∀ {X : Type} {P : Placement C D X} {A B : Op ℂ X},
    T.Has P A → T.Has P B → T.Has P (A-B)

theorem arithmetic (A : C → View K D) : Arithmetic (system A v) where
  inv _ h := Good.inv h
  scale := by
    intro X P B z hz hB
    let _ : Fintype X := Fintype.ofEquiv _ P.basis
    rw [system_iff] at hB ⊢
    exact hB.smul hz
  sub := by
    intro X P A B ha hb
    let _ : Fintype X := Fintype.ofEquiv _ P.basis
    rw [system_iff] at ha hb ⊢
    exact ha.sub hb

structure Readable (h : Physical.Input ℂ D I) (A : Replay.Audience (Σ u, I u) D) : Prop where
  dual : ∀ a b, pin b = ((pin a).1,!(pin a).2) →
    A.DualAt (position D a) (position D b) (Equiv.refl D)
  full : ∀ {X : Type} [Fintype X] [DecidableEq X] (P : Placement (Σ u, I u) D X),
    A.double P (Slot.flipGate (Equiv.prodComm X X))
  local_test : ∀ u, A.localAt (locations (I := I) D u) (fun T => loaded v u h T ∧ Arithmetic T)
  retained : ∀ {X : Type} (P : Placement (Σ u, I u) D X), ∀ T ∈ A.ctx P,
    T.Good = Good v ∧ Arithmetic T

omit [Fintype C] [DecidableEq C] in
theorem readable (hm : Realizes v h f d)
    (hu : Physical.profiles pin p f d) (hg : Physical.Respects (Regular.labels p Γ) g)
    (hw : Physical.Centered (Regular.labels p Γ) w)
    (hs : Physical.Safe (Regular.pinUp pin σ)
      (Many.Local.act (Regular.pinUp pin σ) g (Regular.copies Γ f)) w) :
    Readable pin v h (seats pin σ v g w) where
  dual := meets pin σ v g w
  full P := fullSwap P _ _
  local_test := by
    intro u
    apply localAt
    intro t
    exact ⟨loaded_sheet pin σ v hm hu hg hw hs u t,arithmetic _ _⟩
  retained := by
    rintro X P _ ⟨t,rfl⟩
    exact ⟨rfl,arithmetic _ _⟩


end ReplayOp
end Holant.Channel.Filtration