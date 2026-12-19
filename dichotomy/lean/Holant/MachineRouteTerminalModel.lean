import Holant.MachineRouteNativeCorner
import Holant.MachineRouteOffDiagonal
import Holant.MachineRouteDoubleCorner

/-! A terminal model certifies the regrouped test of a numbered
transfer key. Closed returns have a native pure/reset model inside
one spin block. Different end blocks have zero partial trace. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Chart.Transfer

open Matrix ClassicalSum.Cycle ClassicalSum.Cycle.Transition Pauli.Route
open scoped Classical

variable {X K : Type} [Fintype X] [Field K]

structure ClosedNativeReturn (T : MapOn (X × X) K) where
  Spin : Type
  Spectator : Type
  spinFinite : Fintype Spin
  spectatorFinite : Fintype Spectator
  spectatorDecidable : DecidableEq Spectator
  U : Matrix X (Spin × Spectator) K
  V : Matrix (Spin × Spectator) X K
  reciprocal : letI := spinFinite; letI := spectatorFinite; letI := spectatorDecidable; V * U = 1
  P : Matrix Spin Spin K
  M : Matrix Spin Spin K
  A : MapOn Spin K
  D : MapOn ((Spin × Spectator) × (Spin × Spectator)) K
  pureReturn : Prop
  step : letI := spinFinite; Step P P M A pureReturn
  double : letI := spinFinite; letI := spectatorFinite; letI := spectatorDecidable
    DoubledWithSpectator A D
  dimension : letI := spectatorFinite; (Fintype.card Spectator : K) ≠ 0
  physical : letI := spinFinite; letI := spectatorFinite
    T = embeddedMap (between U V) (between V U) D

def ClosedNativeReturn.reframe [DecidableEq X] {T : MapOn (X × X) K}
    (s : ClosedNativeReturn T) (a : Coordinates X K) :
    ClosedNativeReturn (a.matrixLift.reframe a.matrixLift T) where
  Spin := s.Spin
  Spectator := s.Spectator
  spinFinite := s.spinFinite
  spectatorFinite := s.spectatorFinite
  spectatorDecidable := s.spectatorDecidable
  U := a.U * s.U
  V := s.V * a.V
  reciprocal := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc a.V a.U,a.vu,Matrix.one_mul]
    exact s.reciprocal
  P := s.P
  M := s.M
  A := s.A
  D := s.D
  pureReturn := s.pureReturn
  step := s.step
  double := s.double
  dimension := s.dimension
  physical := by
    let : Fintype s.Spin := s.spinFinite
    let : Fintype s.Spectator := s.spectatorFinite
    exact (congrArg (a.matrixLift.reframe a.matrixLift) s.physical).trans
      (reframe_double_corner a s.U s.V s.D)

section Constructors

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
  (U : Matrix X (A × B) K) (V : Matrix (A × B) X K) (reciprocal : V * U = 1) (dim : (Fintype.card B : K) ≠ 0)

local notation "spectator" => ClassicalSum.Cycle.normalized B K

def ClosedNativeReturn.ofPure {P M N : Matrix A A K} (support : Support P) (pure : Pure P P M N) :
    ClosedNativeReturn (embeddedMap (between U V) (between V U)
      (C (alongside (C M N) spectator) (alongside (C N M) spectator))) where
  Spin := A
  Spectator := B
  spinFinite := inferInstance
  spectatorFinite := inferInstance
  spectatorDecidable := inferInstance
  U := U
  V := V
  reciprocal := reciprocal
  P := P
  M := M
  A := C M N
  D := C (alongside (C M N) spectator) (alongside (C N M) spectator)
  pureReturn := True
  step := ⟨support,support,fun _ => ⟨N,pure,rfl⟩,fun n => (n trivial).elim⟩
  double := .pure M N
  dimension := dim
  physical := rfl

def ClosedNativeReturn.ofReset {P : Matrix A A K} (support : Support P) :
    ClosedNativeReturn (embeddedMap (between U V) (between V U)
      (Z (alongside (C P P) spectator) (alongside (C P P) spectator))) where
  Spin := A
  Spectator := B
  spinFinite := inferInstance
  spectatorFinite := inferInstance
  spectatorDecidable := inferInstance
  U := U
  V := V
  reciprocal := reciprocal
  P := P
  M := 0
  A := Z P P
  D := Z (alongside (C P P) spectator) (alongside (C P P) spectator)
  pureReturn := False
  step := ⟨support,support,False.elim,fun _ => rfl⟩
  double := .reset P P
  dimension := dim
  physical := rfl

end Constructors

theorem ClosedNativeReturn.test {T : MapOn (X × X) K} (s : ClosedNativeReturn T) :
    letI := s.spinFinite
    partialTrace (regroupMap T) ≠ 0 ↔ (s.pureReturn → s.M.trace ≠ 0) := by
  let : Fintype s.Spin := s.spinFinite
  let : Fintype s.Spectator := s.spectatorFinite
  let : DecidableEq s.Spectator := s.spectatorDecidable
  rw [congrArg (fun R : MapOn (X × X) K => partialTrace (regroupMap R)) s.physical]
  exact (partialTrace_regroup_corner s.U s.V s.reciprocal s.D).trans
    ((s.double.partialTrace_nonzero s.dimension).trans s.step.terminal)

theorem ClosedNativeReturn.corner {T : MapOn (X × X) K} (s : ClosedNativeReturn T)
    (live : partialTrace (regroupMap T) ≠ 0) : Corner (partialTrace (regroupMap T)) := by
  let : Fintype s.Spin := s.spinFinite
  let : Fintype s.Spectator := s.spectatorFinite
  let : DecidableEq s.Spectator := s.spectatorDecidable
  have hl := (partialTrace_regroup_corner s.U s.V s.reciprocal s.D).mp (by rwa [← s.physical])
  have g := partial_corner s.step ((s.double.partialTrace_nonzero s.dimension).mp hl)
  rw [s.physical]
  exact partialTrace_regroup_corner_witness s.U s.V s.reciprocal s.D (s.double.partialTrace_corner g s.dimension)

variable {I J L : Type} [Finite K] [Fintype I] [Field L] [DecidableEq X]

theorem regrouped_terminal_models (j : K →+* L) (F : I → MapOn (X × X) K) (src dst : I → J)
    (closed : ∀ i, src i = dst i → ClosedNativeReturn ((F i).map j))
    (mismatch : ∀ i, src i ≠ dst i → partialTrace (regroupMap ((F i).map j)) = 0) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, gate m (regroupMap (F i)) ≠ 0 ↔
      src i = dst i ∧ partialTrace (regroupMap (F i)) ≠ 0 := by
  have map_partial (i : I) : (partialTrace (regroupMap (F i))).map j =
    partialTrace (regroupMap ((F i).map j)) := by
    ext a b
    simp only [partialTrace,Matrix.map_apply,Matrix.of_apply,regroupMap,Matrix.submatrix_apply,map_sum]
  have lift_live (i : I) (h : partialTrace (regroupMap (F i)) ≠ 0) :
      partialTrace (regroupMap ((F i).map j)) ≠ 0 := by
    rw [← map_partial]
    exact fun hz => h (Matrix.ext fun a b => j.injective (by
      simpa only [Matrix.map_apply,Matrix.zero_apply,map_zero] using congrFun (congrFun hz a) b))
  have same (i : I) (h : partialTrace (regroupMap (F i)) ≠ 0) : src i = dst i := by
    by_contra he
    exact lift_live i h (mismatch i he)
  obtain ⟨m,hm,he⟩ := common_corner_overfield j (fun i => partialTrace (regroupMap (F i)))
    (fun i h => by rw [map_partial]; exact (closed i (same i h)).corner (lift_live i h))
  exact ⟨m,hm,fun i => (he i).trans ⟨fun h => ⟨same i h,h⟩,And.right⟩⟩

end Holant.Oracle.Chart.Transfer
