import Holant.MachineCutFrobenius
import Holant.MachineScanGauge

/-! Testing inequalities, zero signals and strict refinements in
the computational coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix Channel Pauli Descent
open scoped Kronecker Classical

variable {X Y Z R I J K Ω : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype R]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq R] [Field K] [Field Ω]

namespace BasisMap

variable {a : BasisMap X Y Ω} {π : Place Ω} {ρ : K →+* Ω}
    {P Q T : Matrix X X Ω} {D E F : Matrix Y Y K}

theorem eq_iff (g : D.map ρ = a.push P) (h : E.map ρ = a.push Q) : P = Q ↔ D = E := by
  constructor
  · intro e
    exact Matrix.ext fun i j => ρ.injective (congrFun (congrFun
      (g.trans ((congrArg a.push e).trans h.symm)) i) j)
  intro e
  exact a.push_injective (g.symm.trans ((congrArg (fun M => M.map ρ) e).trans h))

theorem sig_iff (g : D.map ρ = a.push P) (h : E.map ρ = a.push Q)
    (l : F.map ρ = a.push T) : signal P Q T = 0 ↔ signal D E F = 0 := by
  have t (M : Matrix Y Y K) : ρ (trace M) = trace (M.map ρ) := by
    rw [trace,map_sum]
    rfl
  have e : ρ (signal D E F) = signal P Q T := by
    rw [← signal_move a.vu,signal,map_add,map_sub,map_sub,t,t,t,t,Matrix.map_mul,g,h,l]
    rfl
  rw [← e,map_eq_zero_iff ρ ρ.injective]

theorem Holds.copy [Fintype I] {M : I → Channel.Op X} {N : I → Matrix Y Y K}
    (h : ∀ i, a.Holds π ρ (M i) (N i)) :
    (a.pair a).Holds π ρ (Register.control M M) (Cut.copy N) := by
  unfold Holds at h
  choose V g k using h
  refine ⟨Cut.copy V,?_,?_⟩
  · refine Along.sum (A := fun i => M i ⊗ₖ M i) (B := fun i => V i ⊗ₖ V i) fun i => ?_
    obtain ⟨L,e,r⟩ := g i
    exact ⟨L ⊗ₖ L, by ext; simp [← e],by ext; simp [← r]⟩
  rw [push_copy]
  exact (Cut.copy_map ρ N).trans (congrArg Cut.copy (funext k))

end BasisMap
end Holant.Oracle.Chart.Transfer
