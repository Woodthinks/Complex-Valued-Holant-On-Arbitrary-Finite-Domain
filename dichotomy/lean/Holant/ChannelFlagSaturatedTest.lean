import Holant.ChannelFlagSpinReadout

/-! The test of a local pure state depends only on its projective unitary orbit. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Channel.Filtration.ReplayOp.Spin
open Matrix Finset Controlled Pauli Cook.Directed
open scoped Classical Kronecker

variable {C D V k Z : Type} {I : V → Type} [Field k]
    [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
    [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
    {A : Replay.Audience (Σ u,I u) D} {v : Descent.Place k}
    {pin : (Σ u,I u) ≃ C × Bool} {f h : Physical.Input ℂ D I}


theorem phase_test {X : Type} (x : X → ℂ) {c : ℂ} (hc : star c * c = 1) :
    vecMulVec (c • x) (star (c • x)) = vecMulVec x (star x) := by
  ext i j
  change c * x i * star (c * x j) = x i * star (x j)
  rw [star_mul]
  calc
    _ = (star c * c) * (x i * star (x j)) := by ac_rfl
    _ = _ := by rw [hc,one_mul]

variable {W U : (Σ u,I u) → View ℂ D} (hw : ∀ p,(W p).Isometry) (hu : ∀ p,(U p).Isometry)

theorem probe_phase {T : Replay.System (Σ u,I u) D} (u : V)
    (e : ∃ c : ℂ,star c * c = 1 ∧ matrix W u *ᵥ f u = c • h u) (ht : loaded v u h T) :
    loaded v u f (system W hw T) := by
  obtain ⟨c,hc,he⟩ := e
  refine ⟨ht.1,?_⟩
  let P := Assembly.arena (locations (I := I) D u)
  have eq : (induced W P).g.val = matrix W u := by
    rw [show P = Assembly.arena _ from rfl,induced_arena]
    simp only [locations,position,induced_spot]
    rfl
  rw [system_iff,(isometry _ hw).change,eq,outer,he,phase_test _ hc]
  exact ht.2

theorem agrees_on {T R : Replay.System (Σ u,I u) D} {p : Σ u,I u}
    (h : Replay.Audience.agrees (position D p) T R) (he : W p = U p) :
    Replay.Audience.agrees (position D p) (system W hw T) (system U hu R) := by
  constructor
  · intro M hm
    rw [system_iff,position,induced_spot] at hm ⊢
    rw [he] at hm
    exact h.1 _ hm
  intro M hm
  rw [system_iff,induced_pair,position,induced_spot] at hm ⊢
  rw [he] at hm
  exact h.2 _ hm

end Holant.Channel.Filtration.ReplayOp.Spin
