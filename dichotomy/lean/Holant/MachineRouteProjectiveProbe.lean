import Holant.MachineTerminalNativeProbe
import Holant.MachineRouteJointSlotVisits

/-! A live primal column that matches a pure coefficient up to a unit
scalar gives a numerical reciprocal in the same computed field. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Oracle.Transfer
open Matrix Chart
open scoped Classical

variable {X A K Ω : Type} [Fintype A] [Field K] [Field Ω] [Algebra K Ω]
  {R : Matrix A A K} {M N U U' V V' : Matrix A A Ω} {c : Ω}

theorem projective_probe_inverse
    (fit : R.map (algebraMap K Ω) = c • (U * M * V)) (live : c ≠ 0)
    (um : U * U' = 1) (mu : U' * U = 1)
    (vn : V * V' = 1) (nv : V' * V = 1)
    (mn : M * N = 1) (nm : N * M = 1) :
    ∃ T : Matrix A A K,R * T = 1 ∧ T * R = 1 := by
  let T := c⁻¹ • (V' * N * U')
  have right : R.map (algebraMap K Ω) * T = 1 := by
    rw [fit,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ live,one_smul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V V',vn,Matrix.one_mul,← Matrix.mul_assoc M N,mn,Matrix.one_mul,um]
  have left : T * R.map (algebraMap K Ω) = 1 := by
    rw [fit,Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ live,one_smul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U' U,mu,Matrix.one_mul,← Matrix.mul_assoc N M,nm,Matrix.one_mul,nv]
  exact native_inverse_descends right left

variable {Y : Type} {enc : Y → Word} {L Θ : Y → Type} [∀ y,Field (L y)] [∀ y,Field (Θ y)]
  [∀ y,Algebra (L y) (Θ y)] {e : Index L}
  {R₀ : ∀ y,Matrix A A (L y)}
  (ops : e.RingOps false (fun _ => True) enc)

include ops

theorem read_projective_probe_inverse (read : MatRead enc e R₀)
    (fit : ∀ y, ∃ (M N U U' V V' : Matrix A A (Θ y)) (c : Θ y),
      (R₀ y).map (algebraMap (L y) (Θ y)) = c • (U * M * V) ∧ c ≠ 0 ∧
      U * U' = 1 ∧ U' * U = 1 ∧ V * V' = 1 ∧ V' * V = 1 ∧
      M * N = 1 ∧ N * M = 1) :
    ∃ T : ∀ y,Matrix A A (L y), MatRead enc e T ∧
      ∀ y,R₀ y * T y = 1 ∧ T y * R₀ y = 1 := by
  apply read_native_inverse ops read
  intro y
  obtain ⟨M,N,U,U',V,V',c,eq,hc,um,mu,vn,nv,mn,nm⟩ := fit y
  exact projective_probe_inverse eq hc um mu vn nv mn nm

variable {d b : ℕ} [NeZero d]
  {P Q : ∀ y,Matrix (Fin d) (Fin d) (L y)}
  {s : ∀ y,SlotLift (P y) A} {t : ∀ y,SlotLift (Q y) A}

/-- The forward coefficient is the actual primal column. Search its
reciprocal and emit the same tested transfer box used by the route. -/
theorem read_projective_probe_visit
    (read : MatRead enc e R₀)
    (fit : ∀ y, ∃ (M N U U' V V' : Matrix A A (Θ y)) (c : Θ y),
      (R₀ y).map (algebraMap (L y) (Θ y)) = c • (U * M * V) ∧ c ≠ 0 ∧
      U * U' = 1 ∧ U' * U = 1 ∧ V * V' = 1 ∧ V' * V = 1 ∧
      M * N = 1 ∧ N * M = 1)
    {active pure : Y → Bool} (ha : Tests enc active) (ht : Tests enc pure)
    {i j : Y → Fin b} (hi : Tape enc (fun _ => Tape.number) i) (hj : Tape enc (fun _ => Tape.number) j)
    (p : MatRead enc e P) (q : MatRead enc e Q)
    (su : MatRead enc e (fun y => (s y).U)) (sv : MatRead enc e (fun y => (s y).V))
    (tu : MatRead enc e (fun y => (t y).U)) (tv : MatRead enc e (fun y => (t y).V)) :
    ∃ N : ∀ y,Matrix A A (L y),
      (∀ y,R₀ y * N y = 1 ∧ N y * R₀ y = 1) ∧
      Tape enc (fun y => Tape.opt (keyCode (e.scalar y)))
        (fun y => routeVisitKey (active y) (pure y) (i y) (j y) (P y) (Q y)
          ((s y).bridge (t y) (R₀ y) (N y)) ((t y).bridge (s y) (N y) (R₀ y))) := by
  obtain ⟨N,hN,pair⟩ := read_projective_probe_inverse ops read fit
  exact ⟨N,pair,SlotLift.native_visit_tape ops ha ht hi hj p q su sv tu tv read hN⟩

end Holant.Oracle.Transfer
