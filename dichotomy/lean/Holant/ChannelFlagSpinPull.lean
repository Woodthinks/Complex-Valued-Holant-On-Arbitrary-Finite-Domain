import Holant.ChannelFlagSpinAudience
import Holant.ClassicalProbePlace

/-!
# Rotated local kets and readable frames

Both occurrences of an edge are transformed by paired matrices.
The observer of the unrotated ket can then be used in the coordinates
of the integral chart.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Channel.Filtration.ReplayOp.Spin
open Matrix Finset Controlled Pauli Cook.Directed
open scoped Classical Kronecker

variable {C D V k : Type} {I : V → Type} [Field k]
    [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
    [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
    {W : (Σ u,I u) → View ℂ D} (hw : ∀ c,(W c).Isometry)
    {A : Replay.Audience (Σ u,I u) D} {v : Descent.Place k}
    {pin : (Σ u,I u) ≃ C × Bool} {f h : Physical.Input ℂ D I}

def matrix (W : (Σ u,I u) → View ℂ D) (u : V) :=
  Change.kron (X := fun _ : I u => D) (Y := fun _ : I u => D)
    (fun i => (W ⟨u,i⟩).g.val)

theorem outer {X : Type} [Fintype X] (U : Channel.Op X) (x : X → ℂ) :
    expand U (vecMulVec x (star x)) = vecMulVec (U *ᵥ x) (star (U *ᵥ x)) := by
  rw [expand,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.star_mulVec]

theorem probe {T : Replay.System (Σ u,I u) D} (u : V)
    (e : matrix W u *ᵥ f u = h u) (ht : loaded v u h T) :
    loaded v u f (system W hw T) := by
  refine ⟨ht.1,?_⟩
  let P := Assembly.arena (locations (I := I) D u)
  have eq : (induced W P).g.val = matrix W u := by
    rw [show P = Assembly.arena _ from rfl,induced_arena]
    simp only [locations,position,induced_spot]
    rfl
  rw [system_iff,(isometry _ hw).change,eq,outer,e]
  exact ht.2

theorem readable (ha : Readable pin v h A) (e : ∀ u,matrix W u *ᵥ f u = h u)
    (hd : ∀ a b, pin b = ((pin a).1,!(pin a).2) → W b = (W a).dual) :
    Readable pin v f (audience hw A) where
  dual a b h := dual hw A (ha.dual a b h) (hd a b h)
  full P := full hw A P (ha.full P)
  local_test u := localAt hw A (ha.local_test u) fun _ h =>
    ⟨probe hw u (e u) h.1,arithmetic hw h.2⟩
  retained := by
    rintro X P _ ⟨T,hT,rfl⟩
    exact ⟨(ha.retained P T hT).1,arithmetic hw (ha.retained P T hT).2⟩

end Holant.Channel.Filtration.ReplayOp.Spin
