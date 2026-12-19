import Holant.ChannelFlagScanAudience
import Holant.ChannelFlagScanOuter

/-!
# Replicas on all incidences of a regular cover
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

/-- The two incidences of a loop are distinct colors. -/
def lift (t : Γ) (a : Σ u, I u) : View K D :=
  (frames g w (σ (pin a) * t,(pin a).1)).orient (pin a).2

abbrev locations (D : Type) (u : W) (i : I u) := position D (⟨u,i⟩ : Σ u, I u)

def seats := audience v (lift pin σ g w)

omit [Fintype C] [DecidableEq C] in
theorem meets (a b : Σ u, I u) (e : pin b = ((pin a).1,!(pin a).2)) :
    (seats pin σ v g w).DualAt (position D a) (position D b) (Equiv.refl _) := by
  apply dualAt
  intro t
  refine ⟨(σ (pin a))⁻¹ * (σ (pin b) * t),?_⟩
  simp only [lift,e,mul_inv_cancel_left]
  cases (pin a).2
  · rfl
  exact (View.twice _).symm

variable {g w} {p : C → D → D} {f d : Physical.Input K D I}
    {h : Physical.Input ℂ D I}

def Realizes (v : Place K) (h : Physical.Input ℂ D I) (f d : Physical.Input K D I) :=
  ∀ u, Models v (vecMulVec (h u) (star (h u))) (vecMulVec (f u) (d u))

def loaded (u : W) (h : Physical.Input ℂ D I) (T : Replay.System (Σ u, I u) D) :=
  T.Good = Good v ∧ T.Has (Assembly.arena (locations (I := I) D u))
    (vecMulVec (h u) (star (h u)))

omit [Fintype C] [DecidableEq C] in
theorem loaded_sheet (hm : Realizes v h f d)
    (hu : Physical.profiles pin p f d) (hg : Physical.Respects (Regular.labels p Γ) g)
    (hw : Physical.Centered (Regular.labels p Γ) w)
    (hs : Physical.Safe (Regular.pinUp pin σ)
      (Many.Local.act (Regular.pinUp pin σ) g (Regular.copies Γ f)) w) (u : W) (t : Γ) :
    loaded v u h (system (lift pin σ g w t) v) := by
  refine ⟨rfl,?_⟩
  rw [system_iff,induced_arena]
  simp only [locations,position,induced_spot]
  let a := (t,u)
  have h₁ : Local.Safe
      (Local.action (Local.plain (Physical.atVertex (Regular.pinUp pin σ) g a)) (f u))
      (Physical.atWeight (Regular.pinUp pin σ) w a) := by
    change Local.Safe (Local.action _ (Regular.copies Γ f a)) _
    rw [Physical.at_action]
    exact hs a
  have h₂ := Physical.profiles.dual _ _ (Physical.profiles.up pin p σ hu) hg hw hs a
  exact (hm u).localAt h₁ h₂


end ReplayOp
end Holant.Channel.Filtration