import Holant.ClassicalRouteReference
import Holant.ClassicalRouteMixedReturn

/-! An actual closed schedule produces an ordinary wire return. Its
coefficient in a pure sector is an inverse power of a path selected by the
schedule. A product sector contributes the identity on that block. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed
open Holant.Pauli.Route Holant.ClassicalSum.Cycle.Transition
open Slot.Toral Slot.Hilbert
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {he : ∀ p, N.e p = Equiv.refl D}

omit [DecidableEq D] in
theorem embedded_loop_star {x : W.Point} {M : Op (SpaceAt x)} (h : Proportional M) :
    (W.embedded M)ᴴ = W.embedded Mᴴ := by
  rw [embedded_loop,embedded_loop,expand_star,h.action_star]

theorem Schedule.ordinary_reference (H : Pauli.Physical S) (hf : W.Flat f) {x : W.Formal}
    (s : Schedule W he x x) {scale : ℕ} (hm : 0 < scale)
    (w : Periodic S (W.edgePlacement x) (W.edgeSectors x) (s.rows H hf).relation scale) :
    ∃ (M : ∀ j, Op (SpaceAt (pointAt x j))) (n : ℕ),
      0 < n ∧ n ≤ Fintype.card (D × D) ^ Fintype.card (W.item x.1).J ∧
      (∀ j, (W.Travel f (pointAt x j) (pointAt x j) (M j) ∧ w.reference j = W.liftMap (M j)) ∨
        (w.reference j = Z (W.edgeSectors x j) (W.edgeSectors x j) ∧ M j = 1)) ∧
      ∃ z : (W.item x.1).J → ℂ, (∀ j, z j ≠ 0) ∧
        (N.position x.1).Allows S (∑ j, z j •
          Slot.action ((W.item x.1).L.position x.2 j) ((M j)ᴴ ^ (w.power*n))) := by
  let V' := (W.item x.1).L.position x.2
  have hr (j : (W.item x.1).J) : ∃ M : Op (SpaceAt (pointAt x j)),
      (W.Travel f (pointAt x j) (pointAt x j) M ∧ w.reference j = W.liftMap M) ∨
        (w.reference j = Z (W.edgeSectors x j) (W.edgeSectors x j) ∧ M = 1) := by
    rcases s.reference_at H hf w j with ⟨M,hM,hA,_⟩|⟨hA,_⟩
    · exact ⟨M,.inl ⟨hM,hA⟩⟩
    exact ⟨1,.inr ⟨hA,rfl⟩⟩
  choose M hM using hr
  have hprop (j : (W.item x.1).J) : Proportional (M j) := by
    rcases hM j with ⟨h,_⟩|⟨_,h⟩
    · exact h.proportional hf
    rw [h]
    exact Proportional.id
  have hreturn (j : (W.item x.1).J) :
      (∃ F : Op (D × D), Pure (W.edgeSectors x j) (W.edgeSectors x j) F
        (expand (lift (V' j)) (adjointAction (M j)ᴴ)) ∧
        w.reference j = Holant.ClassicalSum.Cycle.Transition.C F
          (expand (lift (V' j)) (adjointAction (M j)ᴴ))) ∨
      (w.reference j = Z (W.edgeSectors x j) (W.edgeSectors x j) ∧
        W.edgeSectors x j = space (V' j) ∧ (M j)ᴴ = 1) := by
    rcases hM j with ⟨h,hA⟩|⟨hA,h⟩
    · let F := W.embedded (x := pointAt x j) (y := pointAt x j) (M j)
      have hp : Pure (W.edgeSectors x j) (W.edgeSectors x j) F Fᴴ :=
        W.embedded_pure (x := pointAt x j) (y := pointAt x j) (hprop j)
      have heq : Fᴴ = expand (lift (V' j)) (adjointAction (M j)ᴴ) :=
        embedded_loop_star (x := pointAt x j) (hprop j)
      have hC : w.reference j = Holant.ClassicalSum.Cycle.Transition.C F Fᴴ := hA
      rw [heq] at hp hC
      exact .inl ⟨F,hp,hC⟩
    exact .inr ⟨hA,rfl,by rw [h,Matrix.conjTranspose_one]⟩
  obtain ⟨n,hn,hb,z,hz,hg⟩ := w.ordinary_mixed H hm (W.edgeSectors_sectors x) V'
    (fun j => (M j)ᴴ) ((W.item x.1).L.position_iso x.2) (fun j => (hprop j).adjoint) hreturn
  exact ⟨M,n,hn,hb,hM,z,hz,hg⟩

end Holant.Pauli.Sites.Selection
