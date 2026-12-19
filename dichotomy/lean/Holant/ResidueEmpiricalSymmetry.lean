import Holant.ResidueEmpiricalIncidence
import Holant.MachineScanToralSupport
import Holant.MachineScanIncidenceSymmetry
import Holant.ResiduePhaseCommutation

/-! The valuation correction preserves every gate of the ordered scan
in the empirical coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.NormalModel
open Matrix Pauli Cook.Directed Channel Channel.Filtration Descent
open Channel.Filtration.ReplayOp
open Channel.Filtration.Physical (Input)
open scoped Classical Kronecker

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
  {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ}
  {extra : Set ℂ} {y : Input k D I} (n : NormalModel pin b M L extra y)

def incidenceAction (p : Σ w,I w) : Channel.Op D :=
  n.scan.r.magnitudePivot p (n.incidenceMagnitude p) * n.scan.r.pivot p (n.incidenceAngle p)

def incidenceValue (p : Σ w,I w) (j : n.restart.sites.Kept p) : ℂ :=
  (Real.exp ((n.incidenceMagnitude p).val j) : ℂ) * angleUnit ((n.incidenceAngle p).val j)

theorem incidenceAction_left (p : Σ w,I w) :
    n.incidenceAction p * n.restart.sites.rotated n.scan.r.Q p =
      n.restart.sites.rotated n.scan.r.Q p * Matrix.diagonal (n.incidenceValue p) := by
  rw [incidenceAction,Matrix.mul_assoc,n.scan.r.pivot_left,← Matrix.mul_assoc,
    n.scan.r.magnitudePivot_left,Matrix.mul_assoc,Matrix.diagonal_mul_diagonal]
  rfl

theorem incidenceAction_right (p : Σ w,I w) :
    (n.restart.sites.rotated n.scan.r.Q p)ᴴ * n.incidenceAction p =
      Matrix.diagonal (n.incidenceValue p) * (n.restart.sites.rotated n.scan.r.Q p)ᴴ := by
  rw [incidenceAction,← Matrix.mul_assoc,n.scan.r.magnitudePivot_right,Matrix.mul_assoc,
    n.scan.r.pivot_right,← Matrix.mul_assoc,Matrix.diagonal_mul_diagonal]
  rfl

theorem incidenceAction_gate (p : Σ w,I w) (W : n.restart.sites.Profile p) (s : Finset W.L.I) :
    Commute (n.incidenceAction p ⊗ₖ n.incidenceAction p) (W.L.gate s) := by
  rw [incidenceAction,Matrix.mul_kronecker_mul]
  exact (n.scan.r.magnitudePivot_grid_gate n.restart.valid W _ s).mul_left
    (n.scan.r.pivot_commute_grid n.restart.valid W _ s)

theorem incidenceAction_sector (p : Σ w,I w) (W : n.restart.sites.Profile p) (j : W.J) :
    Commute (n.incidenceAction p) (W.E j) :=
  (n.scan.r.magnitudePivot_sector n.restart.valid W _ j).mul_left
    (n.scan.r.pivot_commute_sector n.restart.valid W _ j)

theorem complexIncidence_code (p : Σ w,I w) :
    n.complexIncidence p * n.restart.sites.codeMatrix p =
      n.restart.sites.codeMatrix p * Matrix.diagonal (n.incidenceValue p) := by
  ext x j
  rw [complexIncidence,Matrix.diagonal_mul,Matrix.mul_diagonal,Sites.codeMatrix,Matrix.of_apply]
  by_cases e : n.restart.sites.code p j = x
  · subst x
    simp only [ite_true,one_mul,mul_one]
    exact n.incidenceFactor_code p j
  · simp only [ite_eq_right e,mul_zero,zero_mul]

theorem complexIncidence_chart (U : (Σ w,I w) → Channel.Op D)
    (place : ∀ p, U p * n.restart.sites.rotated n.scan.r.Q p =
      Sites.matrixAtPort pin n.fitted.u p * n.restart.sites.codeMatrix p)
    (p : Σ w,I w) :
    n.complexIncidence p * (U p * n.restart.sites.rotated n.scan.r.Q p) =
      (U p * n.incidenceAction p) * n.restart.sites.rotated n.scan.r.Q p := by
  let A := Sites.matrixAtPort pin n.fitted.u p
  have hA : Fiber.Stays (n.scan.r.refined pin (pin p).1) A := by
    have h := n.fitted.preserves (pin p).1
    unfold A Sites.matrixAtPort Sites.primal
    cases (pin p).2
    · exact h.1
    · exact fun x z e => (h.2 z x e).symm
  have move : Commute (n.complexIncidence p) A :=
    Channel.diagonal_commute_of_stays _ (n.scanIncidenceFactor p.1 p.2) A hA
  calc
    _ = n.complexIncidence p * (A * n.restart.sites.codeMatrix p) := by rw [place]
    _ = A * (n.complexIncidence p * n.restart.sites.codeMatrix p) := by
      rw [← Matrix.mul_assoc,move.eq,Matrix.mul_assoc]
    _ = (U p * n.incidenceAction p) * n.restart.sites.rotated n.scan.r.Q p := by
      rw [n.complexIncidence_code,← Matrix.mul_assoc,← place,Matrix.mul_assoc,
        ← n.incidenceAction_left,← Matrix.mul_assoc]

theorem complexIncidence_chart_right (U : (Σ w,I w) → Channel.Op D)
    (place : ∀ p, U p * n.restart.sites.rotated n.scan.r.Q p =
      Sites.matrixAtPort pin n.fitted.u p * n.restart.sites.codeMatrix p)
    (p : Σ w,I w) :
    (U p * n.restart.sites.rotated n.scan.r.Q p)ᴴ * n.complexIncidence p =
      (n.restart.sites.rotated n.scan.r.Q p)ᴴ * n.incidenceAction p * (U p)ᴴ := by
  let V := U p * n.restart.sites.rotated n.scan.r.Q p
  let c (x : D) := n.scanIncidenceFactor p.1 p.2 (n.scan.r.refined pin (pin p).1 x)
  have h : Matrix.diagonal c * V = V * Matrix.diagonal (n.incidenceValue p) := by
    calc
      _ = (U p * n.incidenceAction p) * n.restart.sites.rotated n.scan.r.Q p :=
        n.complexIncidence_chart U place p
      _ = _ := by
        rw [Matrix.mul_assoc,n.incidenceAction_left,← Matrix.mul_assoc]
  show Vᴴ * Matrix.diagonal c = _
  rw [n.incidenceAction_right,Matrix.mul_assoc,← Matrix.conjTranspose_mul]
  change Vᴴ * Matrix.diagonal c = Matrix.diagonal (n.incidenceValue p) * Vᴴ
  ext j x
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.conjTranspose_apply]
  by_cases e : V x j = 0
  · simp [e]
  have q := congrFun (congrFun h x) j
  change (Matrix.diagonal c * V) x j = (V * Matrix.diagonal (n.incidenceValue p)) x j at q
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (V x j)] at q
  rw [mul_right_cancel₀ e q,mul_comm]

theorem incidence_mask_stable (U : (Σ w,I w) → Channel.Op D)
    (place : ∀ p, U p * n.restart.sites.rotated n.scan.r.Q p =
      Sites.matrixAtPort pin n.fitted.u p * n.restart.sites.codeMatrix p)
    (p : Σ w,I w) (W : n.restart.sites.Profile p) (s : Finset W.L.I) :
    Commute (n.complexIncidence p ⊗ₖ n.complexIncidence p)
      (Channel.expand (U p ⊗ₖ U p) (W.L.gate s)) := by
  let V := n.restart.sites.rotated n.scan.r.Q p
  let P := V * Vᴴ
  have left : (P ⊗ₖ P) * W.L.gate s = W.L.gate s := by
    simp only [Slot.Grid.gate,Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have held : P * W.L.V j = W.L.V j := n.scan.r.occupied W j
    simp only [Slot.exchange,Channel.expand,← Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul,held]
  have right : W.L.gate s * (P ⊗ₖ P) = W.L.gate s := by
    have eq := congrArg Matrix.conjTranspose left
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,Positive.gate_star] at eq
    have hp : Pᴴ = P := by simp [P,Matrix.conjTranspose_mul]
    simpa only [hp] using eq
  exact Channel.commute_expand_supported_pair _ _ _ _ V (n.complexIncidence_chart U place p)
    (n.complexIncidence_chart_right U place p) left right (n.incidenceAction_gate p W s)

theorem incidence_sector_stable (U : (Σ w,I w) → Channel.Op D)
    (place : ∀ p, U p * n.restart.sites.rotated n.scan.r.Q p =
      Sites.matrixAtPort pin n.fitted.u p * n.restart.sites.codeMatrix p)
    (p : Σ w,I w) (W : n.restart.sites.Profile p) (j : W.J) :
    Commute (n.complexIncidence p) (Channel.expand (U p) (W.E j)) := by
  let V := n.restart.sites.rotated n.scan.r.Q p
  let P := V * Vᴴ
  have left : P * W.E j = W.E j := by
    rw [← W.L.supp,← Matrix.mul_assoc,n.scan.r.occupied W j]
  have right : W.E j * P = W.E j := by
    have eq := congrArg Matrix.conjTranspose left
    have hP : Pᴴ = P := by simp [P,Matrix.conjTranspose_mul]
    have hE : (W.E j)ᴴ = W.E j := by rw [← W.L.supp]; simp [Matrix.conjTranspose_mul]
    simpa only [Matrix.conjTranspose_mul,hP,hE] using eq
  exact Channel.commute_expand_supported _ _ _ _ V (n.complexIncidence_chart U place p)
    (n.complexIncidence_chart_right U place p) left right (n.incidenceAction_sector p W j)

theorem incidence_active_stable (U : (Σ w,I w) → Channel.Op D)
    (place : ∀ p, U p * n.restart.sites.rotated n.scan.r.Q p =
      Sites.matrixAtPort pin n.fitted.u p * n.restart.sites.codeMatrix p)
    (p : Σ w,I w) (W : n.restart.sites.Profile p) :
    Commute (n.complexIncidence p) (Channel.expand (U p) (n.restart.sites.active p)) := by
  rw [← W.panel.total,Channel.expand_sum]
  show n.complexIncidence p * (∑ j, Channel.expand (U p) (W.E j)) =
    (∑ j, Channel.expand (U p) (W.E j)) * n.complexIncidence p
  rw [Matrix.mul_sum,Matrix.sum_mul]
  exact Finset.sum_congr rfl fun j _ => (n.incidence_sector_stable U place p W j).eq

private theorem reduction_commute {J : Type} [Fintype J] [DecidableEq J]
    (F : Matrix J J n.place.A) {M : Channel.Op J} {T : Matrix J J k}
    (h : Oracle.Chart.Transfer.Along n.place M T) (hc : Commute (F.map n.place.A.subtype) M) :
    Commute (F.map n.place.reduce) T := by
  obtain ⟨A,hA,rfl⟩ := h
  have eq : F * A = A * F := by
    have e : (F * A).map n.place.A.subtype = (A * F).map n.place.A.subtype := by
      rw [Matrix.map_mul,Matrix.map_mul,hA]
      exact hc.eq
    exact Matrix.ext fun x y => n.place.A.subtype_injective (congrFun (congrFun e x) y)
  show F.map n.place.reduce * A.map n.place.reduce = A.map n.place.reduce * F.map n.place.reduce
  rw [← Matrix.map_mul,← Matrix.map_mul,eq]

theorem incidence_commute (p : Σ w,I w) {M : Channel.Op D} {T : Matrix D D k}
    (h : Oracle.Chart.Transfer.Along n.place M T) (hc : Commute (n.complexIncidence p) M) :
    Commute (n.empiricalGauge p.1 p.2).val T := by
  rw [← n.integralIncidence_reduce p]
  exact n.reduction_commute (n.integralIncidence p) h
    ((n.integralIncidence_complex p).symm ▸ hc)

theorem incidence_pair_commute (p : Σ w,I w) {M : Channel.Op (D × D)}
    {T : Matrix (D × D) (D × D) k} (h : Oracle.Chart.Transfer.Along n.place M T)
    (hc : Commute (n.complexIncidence p ⊗ₖ n.complexIncidence p) M) :
    Commute ((n.empiricalGauge p.1 p.2).val ⊗ₖ (n.empiricalGauge p.1 p.2).val) T := by
  rw [← n.integralIncidence_reduce p,← Oracle.Chart.Transfer.pair_map]
  exact n.reduction_commute (n.integralIncidence p ⊗ₖ n.integralIncidence p) h (by
    rw [Oracle.Chart.Transfer.pair_map,n.integralIncidence_complex]
    exact hc)

end Holant.Many.Restart.EmpiricalScan.NormalModel
