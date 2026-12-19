import Holant.MachineWeylShrink
import Holant.MachineWeylPresentation
import Holant.MachineRelayCut

/-!
# Applicability of the finite search after propagation

The only modular restriction in this step is that the physical
dimension survives. The proof uses no chart entries as input.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Holant.Pauli.Projective
open Matrix Channel Oracle.Chart
variable {D I K Ω : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype I] [AddCommGroup I] [Field K] [Field Ω]
  (T : Projective D I) {U V : Op D} (uv : U * V = 1) (vu : V * U = 1)
  (O : ValuationSubring ℂ) (ρ : O →+* Ω) (unit : ∀ z, ρ z ≠ 0 → IsUnit z)
  (θ : K →+* Ω)
  {Q : I → Relay.Label D K} {d : ℕ}

include uv vu unit in
theorem specialized_search
    (hd : Fintype.card D ≤ d) (hp : (Fintype.card D : Ω) ≠ 0)
    (h : ∀ i, Relay.Source O.subtype ρ θ (T.changed U V i) (Q i)) :
    Oracle.Chart.Weyl.Applicable d (fun i => (Q i).map θ) := by
  classical
  let M := T.planes
  obtain ⟨W⟩ := T.realization M
  choose A ha hb using h
  have g : Oracle.Chart.Weyl.Coordinates (fun i => (A i).map O.subtype)
      (U * W.mat) (W.matᴴ * V) M.chars := by
    simp only [ha,changed]
    exact W.gauge uv vu
  have z := W.sizes
  have hh : (Fintype.card M.L : Ω) ≠ 0 := by rwa [z.2]
  refine ⟨M.T,M.L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,z.1.le.trans hd,z.2.le.trans hd,?_⟩
  have w : (fun i => (Q i).map θ) = fun i => (A i).map ρ := funext fun i => (hb i).symm
  rw [w]
  refine g.residue O ρ unit A (fun i => ?_) hh
  rw [ha]
  exact ⟨_,_,T.moved_pair i uv vu⟩

end Holant.Pauli.Projective
