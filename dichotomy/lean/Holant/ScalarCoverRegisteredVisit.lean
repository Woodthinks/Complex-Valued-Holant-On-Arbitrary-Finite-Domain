import Holant.ClassicalRoutePrefix
import Holant.ClassicalRouteSlotReduction
import Holant.ClassicalRouteChoiceScale
import Holant.MachineGuidePure

/-! Recover the physical bond from a non-reset computed visit and
compare its computed primal with the coefficient realized by that visit. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

namespace Holant.Oracle.Chart.Transfer

open Matrix ClassicalSum.Cycle ClassicalSum.Cycle.Transition

variable {X k : Type} [Fintype X] [Field k] {ν : Descent.Place k}

omit [Fintype X] in
theorem Along.primal_of_visit {M₀ N₀ : Matrix X X ℂ} {M N R S : Matrix X X k}
    (physical : Along ν (C M₀ N₀) (C R S))
    (left : Along ν M₀ M) (right : Along ν N₀ N) (live : M ≠ 0) (invLive : N ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ R = c • M := by
  have h := (left.transfer_conjugation right).functional physical
  have swap : C N M = C S R := by
    ext i j
    change N i.1 j.1 * M j.2 i.2 = S i.1 j.1 * R j.2 i.2
    have eq := congrArg (fun Q : MapOn X k => Q (j.2,j.1) (i.2,i.1)) h
    change M j.2 i.2 * N i.1 j.1 = R j.2 i.2 * S i.1 j.1 at eq
    exact (mul_comm _ _).trans (eq.trans (mul_comm _ _))
  exact Pauli.Route.conjugation_inverse_smul invLive live swap

end Holant.Oracle.Chart.Transfer

namespace Holant.Pauli.Sites.Selection

open Matrix Channel Cook.Directed Change ClassicalSum.Cycle ClassicalSum.Cycle.Transition
open Oracle.Chart.Transfer

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} (W : N.Selection)
  {f : ∀ v, Config (Local I (fun _ => D) v) → ℂ}
  {k : Type} [Field k] (ν : Descent.Place k)

theorem transition_bond_of_residue (hf : W.Flat f) (v : V) (i j : W.Positions v)
    (different : i ≠ j) (a : W.LabelsAt v) {c : ℂ}
    (ready : Change.Ready (c • W.ketAt f v a))
    (g₀ g₁ : Route.Coordinates (D × D) ℂ)
    {P Q M : Matrix (D × D) (D × D) k} {R : MapOn (D × D) k} {pure : Prop}
    (left : Along ν (g₀.U * W.firstSpace v i a * g₀.V) P)
    (right : Along ν (g₁.U * (W.firstSpace v j a)ᵀ * g₁.V) Q)
    (visit : Along ν (g₀.reframe g₁ (W.transition f v i j a)) R)
    (step : Step P Q M R pure) (rank : 1 < P.rank) (actual : pure) : ready.Bond i j := by
  apply Classical.byContradiction
  intro notBond
  have specialized := left.transfer_reset right step.finish.unit
  have physicalReset : W.transition f v i j a = Z (W.firstSpace v i a) (W.firstSpace v j a)ᵀ :=
    W.transition_mixed i j a hf different ready notBond
  have eq : R = Z P Q := visit.functional (by rw [physicalReset,g₀.reframe_reset g₁]; exact specialized)
  exact ((Oracle.Transfer.nonreset_iff step rank).mpr actual) eq

theorem visitRows_bond_of_residue (H : Pauli.Physical S) (hf : W.Flat f)
    (he : ∀ p,N.e p = Equiv.refl D) (v : V) (i j : W.Positions v)
    (different : i ≠ j) (a : W.LabelsAt v) {c : ℂ}
    (ready : Change.Ready (c • W.ketAt f v a))
    (g₀ g₁ : Route.Coordinates (D × D) ℂ)
    {P Q M : Matrix (D × D) (D × D) k} {R : MapOn (D × D) k} {pure : Prop}
    (left : Along ν (g₀.U * W.firstSpace v i a * g₀.V) P)
    (right : let visit := W.visitRows H hf he v i j different
      let t := W.oppositeFormal he ⟨⟨v,j.1⟩,j.2⟩
      Along ν (g₁.U * W.edgeSectors t (visit.b a) * g₁.V) Q)
    (visit : Along ν (g₀.reframe g₁ ((W.visitRows H hf he v i j different).maps a)) R)
    (step : Step P Q M R pure) (rank : 1 < P.rank) (actual : pure) : ready.Bond i j := by
  change Along ν (g₁.U * ((W.item (N.σ ⟨v,j.1⟩)).L.matrixSector
    ((W.wireIndex he ⟨v,j.1⟩).axis j.2)
    ((W.wireIndex he ⟨v,j.1⟩).label (a j.1))) * g₁.V) Q at right
  rw [(W.wireIndex he ⟨v,j.1⟩).transfer] at right
  exact W.transition_bond_of_residue ν hf v i j different a ready g₀ g₁ left right visit step rank actual

end Holant.Pauli.Sites.Selection
