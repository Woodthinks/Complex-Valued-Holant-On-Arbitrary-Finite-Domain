import Holant.MachineFibrePhysicalAnswer
import Holant.MachineFibreLayoutGuard

/-! Dead choices use the dummy layout and zero local coefficients.
The same access interface remains available on all choices. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre
open Oracle
open scoped Classical

theorem value_zero_of_gate_zero {K : Type} [Field K] (B : Fibre K) (v : Fin B.reg.v)
    (zero : B.data v = 0) : B.value = 0 := by
  unfold value
  apply Finset.sum_eq_zero
  intro x hx
  apply Finset.sum_eq_zero
  intro y hy
  apply Finset.prod_eq_zero (Finset.mem_univ v)
  rw [zero]
  rfl

end Holant.Quadratic.Mixed.WeylNetwork.Fibre

namespace Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads
open Oracle Quadratic.Mixed.WeylNetwork Rigid
open scoped Classical
attribute [local instance] Quadratic.Mixed.portFinite Quadratic.Mixed.portDecidable

variable {X D : Type} [Fintype D] {enc : X → Word} {S : X → Data D} {a w : ℕ}
  {K : X → Type} [∀ x,Field (K x)] {e : Oracle.Index K} {G : ∀ x,PhysicalLayout (S x) a}
  (P : HeadPacketReads enc e G w) (active : X → Prop) (c : P.Coefficients)

def guardedCoefficients : P.Coefficients := fun x i z => if active x then c x i z else 0

omit [Fintype D] in
theorem guarded_coefficients_read (ops : e.RingOps false (fun _ => True) enc)
    (test : Tests enc active)
    (readActive : ∀ {Y : Type} {code : Y → Word} (t : Y → X)
      (i : ∀ y,Fin (P.fibre (t y)).reg.v) (z : ∀ y,(P.fibre (t y)).Key (i y)),
      Computes code (fun y => enc (t y)) → Counts code (fun y => (i y).val) →
      Oracle.Positions code (fun y => Source.order (P.fibre (t y)).reg (i y)) (fun y => (z y).1) →
      Oracle.Positions code (fun y => (P.fibre (t y)).leftOrder (i y)) (fun y => (z y).2.1) →
      Oracle.Positions code (fun y => (P.fibre (t y)).rightOrder (i y)) (fun y => (z y).2.2) →
      (∀ y,active (t y)) → (e.pull t).Item false (fun _ => True) code (fun y => c (t y) (i y) (z y))) :
    P.ReadCoefficients (P.guardedCoefficients active c) := by
  intro Y code t i z ht hi hr hu hv
  apply Builds.cases (fun y => active (t y)) (test.read t ht)
  · let r : {y // active (t y)} → Y := Subtype.val
    have h := readActive (t ∘ r) (fun y => i (r y)) (fun y => z (r y))
      (ht.read r (.identity _)) (hi.read r (.identity _)) (hr.read r (.identity _))
      (hu.read r (.identity _)) (hv.read r (.identity _)) (fun y => y.property)
    exact h.cong (fun y => by simp [guardedCoefficients,y.property,r])
  · let r : {y // ¬active (t y)} → Y := Subtype.val
    exact ((ops.read (t ∘ r) (ht.read r (.identity _))).zero).cong
      (fun y => by simp [guardedCoefficients,y.property,r])

theorem filled_guarded_access (h : Reads enc G) (ops : e.RingOps false (fun _ => True) enc)
    (_test : Tests enc active) (read : P.ReadCoefficients (P.guardedCoefficients active c)) :
    Fibre.Access enc e (P.filled (P.guardedCoefficients active c)) :=
  P.filled_access _ h ops read

omit [Fintype D] in
theorem filled_guarded_dead_value (x : X) (dead : ¬active x) (v : Fin (P.fibre x).reg.v) :
    (P.filled (P.guardedCoefficients active c) x).value = 0 := by
  apply Fibre.value_zero_of_gate_zero (P.filled (P.guardedCoefficients active c) x) v
  funext r u z
  simp [filled,guardedCoefficients,dead]

end Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads
