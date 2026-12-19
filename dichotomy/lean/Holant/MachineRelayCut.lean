import Holant.MachineRelayDescent
import Holant.MachineCut
import Holant.ClassicalLineRead

/-!
# Distinguishability after reducing the propagated packet

The trace of each rank-one idempotent is one. Together with the
zero products this prevents both merging and disappearance of
labels, in arbitrary residue characteristic.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Pauli.Projective
open Matrix Channel Oracle.Chart Oracle.Chart.Relay

variable {D I R K Ω : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype I] [AddCommGroup I] [CommRing R] [Field K] [Field Ω]
  (T : Projective D I) {U V : Op D} (vu : V * U = 1)
  {u : R →+* ℂ} (hu : Function.Injective u) {ρ : R →+* Ω} {θ : K →+* Ω}
  {M : I → Label D K}

def changed (T : Projective D I) (U V : Op D) (i : I) :=
  Stack.action U V * T.lineProjector i * Stack.action V U

include vu in
theorem changed_trace (i : I) : Matrix.trace (T.changed U V i) = 1 := by
  classical
  have e := T.readerFrame.unit_trace i i
  rw [← T.line_unit,ite_eq_left rfl] at e
  rw [changed,Matrix.trace_mul_comm _ (Stack.action V U),
    ← Matrix.mul_assoc,Stack.inv vu,Matrix.one_mul,e]

include vu hu in
theorem specialized_cut (h : ∀ i, Source u ρ θ (T.changed U V i) (M i)) :
    Cut M := by
  classical
  choose A ha hb using h
  have x : Function.Injective (u.mapMatrix : Label D R → Label D ℂ) := by
    intro m n e
    exact Matrix.ext fun i j => hu (congrFun (congrFun e i) j)
  have y : Function.Injective (θ.mapMatrix : Label D K → Label D Ω) := by
    intro m n e
    exact Matrix.ext fun i j => θ.injective (congrFun (congrFun e i) j)
  have hu' (i) : u.mapMatrix (A i) = T.changed U V i := ha i
  have hb' (i) : θ.mapMatrix (M i) = ρ.mapMatrix (A i) := (hb i).symm
  constructor
  · intro i
    apply y
    rw [map_mul,hb',← map_mul]
    apply congrArg ρ.mapMatrix
    apply x
    rw [map_mul,hu',changed,Matrix.mul_assoc,← Matrix.mul_assoc (Stack.action V U),
      ← Matrix.mul_assoc (Stack.action V U),Stack.inv vu,Matrix.one_mul,
      ← Matrix.mul_assoc (Stack.action U V * T.lineProjector i),Matrix.mul_assoc (Stack.action U V) (T.lineProjector i),
      T.line_resolution.idem]
  · intro i j hne
    apply y
    rw [map_mul,hb',hb',← map_mul,map_zero,← map_zero ρ.mapMatrix]
    apply congrArg ρ.mapMatrix
    apply x
    rw [map_mul,hu',hu',map_zero,changed,changed,Matrix.mul_assoc,
      ← Matrix.mul_assoc (Stack.action V U),← Matrix.mul_assoc (Stack.action V U),
      Stack.inv vu,Matrix.one_mul,← Matrix.mul_assoc (Stack.action U V * T.lineProjector i),
      Matrix.mul_assoc (Stack.action U V) (T.lineProjector i),T.line_resolution.orth i j hne,
      Matrix.mul_zero,Matrix.zero_mul]
  intro i he
  have z : Matrix.trace (A i) = 1 := by
    apply hu
    rw [map_one,← T.changed_trace vu i,← ha]
    simp [Matrix.trace]
  have w : (A i).map ρ = 0 := by
    change ρ.mapMatrix (A i) = 0
    rw [← hb',he,map_zero]
  apply one_ne_zero (α := Ω)
  rw [← map_one ρ,← z,show ρ (Matrix.trace (A i)) = Matrix.trace ((A i).map ρ)
    from by simp [Matrix.trace],w,Matrix.trace_zero]

end Holant.Pauli.Projective
