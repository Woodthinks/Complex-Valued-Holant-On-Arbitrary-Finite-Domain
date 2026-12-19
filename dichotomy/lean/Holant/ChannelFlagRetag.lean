import Holant.ChannelFlagPart
import Holant.ChannelFlagAnchor

/-!
# Relabeling the ports of a template

Local safety uses all independent block bases, so it only depends on
the typed array up to a permutation of its ports. This lets the prime
bound be chosen for canonical port sets of each size.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Channel.Filtration.Local
open Finset
open scoped Classical

variable {I J D K : Type} [Field K] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]
  {p : I → D → D} {f d : Data K I D}

def retag {R : Type} (e : J ≃ I) (f : Data R I D) : Data R J D := fun x => f (x ∘ e.symm)

omit [Field K] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype D] [DecidableEq D] in
theorem retag_back (e : J ≃ I) (f : Data K I D) : retag e.symm (retag e f) = f := by
  funext x
  simp [retag,Function.comp_def]

omit [DecidableEq D] in
theorem retag_action (e : J ≃ I) (A : Family K I D) (f : Data K I D) :
    action (A ∘ e) (retag e f) = retag e (action A f) := by
  funext x
  let a : (J → D) ≃ (I → D) := Equiv.arrowCongr e (Equiv.refl D)
  change action (A ∘ e) (retag e f) x = action A f (x ∘ e.symm)
  rw [action,action,← a.sum_comp]
  refine sum_congr rfl fun y _ => congrArg (· * f (y ∘ e.symm)) ?_
  rw [kernel,kernel,← e.prod_comp]
  exact prod_congr rfl fun j _ => by simp [a]

omit [DecidableEq I] [DecidableEq J] [Fintype D] [DecidableEq D] in
theorem retag_safe (e : J ≃ I) (f : Data K I D) (w : I → D → ℝ) :
    Safe (retag e f) (w ∘ e) ↔ Safe f w := by
  constructor
  · intro h x hx
    have ht := h (x ∘ e) (by simpa [retag,Function.comp_def] using hx)
    rw [value,← e.sum_comp]
    exact ht
  intro h y hy
  have ht := h (y ∘ e.symm) hy
  rw [value,← e.sum_comp] at ht
  simpa [value] using ht

theorem Anchor.retagged (h : Anchor p f d) (e : J ≃ I) :
    Anchor (p ∘ e) (retag e f) (retag e d) := by
  constructor
  · let a : (J → D) ≃ (I → D) := Equiv.arrowCongr e (Equiv.refl D)
    have hn := h.nz
    rw [pairing,← a.sum_comp] at hn
    exact hn
  intro g hg w hw hs
  let G := g ∘ e.symm
  let W := w ∘ e.symm
  have hG : Physical.Respects p G := by
    intro i
    simpa [G] using hg (e.symm i)
  have hW : Physical.Centered p W := by
    intro i t
    simpa [W] using hw (e.symm i) t
  have he : g = G ∘ e := by funext i; simp [G]
  have hw' : w = W ∘ e := by funext i; simp [W]
  rw [he,hw'] at hs ⊢
  change Safe (action (plain G ∘ e) (retag e f)) (W ∘ e) at hs
  change Safe (action (opposite G ∘ e) (retag e d)) ((-W) ∘ e)
  rw [retag_action,retag_safe] at hs ⊢
  exact h.safe G hG W hW hs

end Holant.Channel.Filtration.Local
