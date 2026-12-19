import Holant.ClassicalRouteTensorLines
import Holant.ClassicalRouteNormalizedGate
import Holant.ClassicalRouteCentralSlot
import Holant.ChannelFlagSaturatedRotation

/-! A toral gate with an arbitrary block scalar and one supported slot
operator has precisely that operator's projective line on the selected
slot. Every spectator slot has the identity line. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace Holant.Pauli.Sites.Profile.Diagonal

open Matrix Holant.Channel Holant.Cook.Directed Change Slot.Toral Gauge Mixing
open Holant.Channel.Saturation
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {p : Σ v, I v} {P : N.Profile p}
  (A : P.Diagonal r)

abbrev phaseAt (j : P.J) (i : P.L.I) (δ : N.Kept p → ℝ) : Op (P.L.T j i) :=
  angleGate (A.F j i) (Slot.Toral.axis (A.label j) i δ)

theorem phase_action (H : Pauli.Physical S) (j : P.J) {δ : N.Kept p → ℝ}
    (hδ : δ ∈ toral (N.returnSet p) (r.Q p)) :
    ∃ d : ℂ,d ≠ 0 ∧ Channel.expand (N.inclusion p) (angleGate (r.Q p) δ) * P.L.V j =
      d • (P.L.V j * Change.kron (fun i => A.phaseAt j i δ)) := by
  let F := A.F j
  let V := P.L.V j
  let U := Change.kron (fun i => (F i).val)
  let θ := fun i => Slot.Toral.axis (A.label j) i δ
  let B := Channel.expand (N.rotated r.Q p) (Matrix.diagonal (angleUnit ∘ δ))
  have hB : Channel.expand (N.inclusion p) (angleGate (r.Q p) δ) = B := by
    change Channel.expand (N.inclusion p) (Channel.expand (r.Q p).val (Matrix.diagonal (angleUnit ∘ δ))) =
      Channel.expand (N.inclusion p * (r.Q p).val) (Matrix.diagonal (angleUnit ∘ δ))
    exact expand_comp _ _ _
  obtain ⟨a,ha⟩ := A.decompose j H hδ
  let d := angleUnit a
  let T := Change.kron (fun i => Matrix.diagonal (angleUnit ∘ θ i))
  have hD : Matrix.diagonal (angleUnit ∘ δ ∘ A.label j) = d • T := by
    rw [show T = Change.kron (fun i => Matrix.diagonal (angleUnit ∘ θ i)) from rfl,
      Filtration.Positive.kron_diagonal,← Matrix.diagonal_smul]
    apply congrArg Matrix.diagonal
    funext x
    change angleUnit (δ (A.label j x)) = d * ∏ i, angleUnit (θ i (x i))
    rw [ha,angle_add,angle_sum]
  have h := (A.fit j).action (r.occupied P j) hδ angleUnit
  change B * (V*U) = (V*U) * Matrix.diagonal (angleUnit ∘ δ ∘ A.label j) at h
  rw [hD,Matrix.mul_smul] at h
  have hU : U * Uᴴ = 1 := by
    rw [show U = Change.kron (fun i => (F i).val) from rfl,kron_star,kron_mul]
    simp only [rot_right,kron_one]
  have hT : U*T*Uᴴ = Change.kron (fun i => A.phaseAt j i δ) := by
    change kron (fun i => (F i).val) * kron (fun i => Matrix.diagonal (angleUnit ∘ θ i)) *
      (kron (fun i => (F i).val))ᴴ = _
    rw [kron_star,kron_mul,kron_mul]
    rfl
  refine ⟨d,Complex.exp_ne_zero _,?_⟩
  rw [hB]
  calc
    B * V = (B * (V*U)) * Uᴴ := by
      simp only [Matrix.mul_assoc]
      rw [hU,Matrix.mul_one]
    _ = d • (V * (U*T*Uᴴ)) := by rw [h,Matrix.smul_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hT]

theorem phase_factor_lines (H : Pauli.Physical S) (i : P.L.I) (M : ∀ j, Op (P.L.T j i))
    (hM : ∀ j, M j ≠ 0) {δ : N.Kept p → ℝ} (hδ : δ ∈ toral (N.returnSet p) (r.Q p))
    (z : P.J → ℂ) (hz : ∀ j, z j ≠ 0)
    (h : Channel.expand (N.inclusion p) (angleGate (r.Q p) δ) =
      ∑ j, z j • Slot.action (P.L.position i j) (M j)) (j : P.J) :
    ∀ k, ∃ c : ℂ,c ≠ 0 ∧ A.phaseAt j k δ =
      c • Function.update (fun l : P.L.I => (1 : Op (P.L.T j l))) i (M j) k := by
  let V := P.L.V j
  let Q := fun j => Slot.action (P.L.position i j) (M j)
  let M' : ∀ k, Op (P.L.T j k) := Function.update (fun _ => 1) i (M j)
  let B := Change.kron (Change.select M' {i})
  have hM' : M' i = M j := Function.update_self _ _ _
  have hQ (j : P.J) : Q j * P.E j = Q j := by
    rw [← P.L.position_range i j,← Slot.action_one,
      show Q j = Slot.action (P.L.position i j) (M j) from rfl,Slot.action_mul (P.L.position_iso i j),Matrix.mul_one]
  have hV : P.E j * V = V := by
    rw [← P.L.supp j,Matrix.mul_assoc,P.L.iso,Matrix.mul_one]
  have hQV : Q j * V = V*B := by
    change Slot.action (Slot.chart V i) (M j) * V = _
    rw [← hM',Slot.Hilbert.one_action,Channel.expand,Matrix.mul_assoc _ Vᴴ V,P.L.iso,Matrix.mul_one]
  obtain ⟨d,hd,hD⟩ := A.phase_action H j hδ
  have e : d • (V * Change.kron (fun i => A.phaseAt j i δ)) = z j • (V*B) := by
    rw [← hD,h]
    change (∑ j, z j • Q j) * V = _
    calc
      _ = (∑ j, z j • Q j) * (P.E j * V) := congrArg _ hV.symm
      _ = _ := by rw [← Matrix.mul_assoc,Route.block_reverse P.panel.sectors hQ,Matrix.smul_mul,hQV]
  have e' := congrArg (fun T : Matrix D (Config (P.L.T j)) ℂ => Vᴴ * T) e
  have hIso : Vᴴ * V = 1 := P.L.iso j
  simp only [Matrix.mul_smul,← Matrix.mul_assoc Vᴴ V,hIso,Matrix.one_mul] at e'
  have hB (k : P.L.I) : Change.select M' {i} k ≠ 0 := by
    by_cases e : k = i
    · subst k
      simpa only [Change.select,Finset.mem_singleton_self,ite_true,hM'] using hM j
    rw [Change.select,ite_eq_right (by simpa using e)]
    exact one_ne_zero
  have ee : Change.kron (fun i => A.phaseAt j i δ) = (d⁻¹ * z j) • B := by
    have h' := congrArg (d⁻¹ • ·) e'
    rwa [inv_smul_smul₀ hd,smul_smul] at h'
  intro k
  obtain ⟨c,hc,hk⟩ := Change.kron_factor_line _ _ hB (mul_ne_zero (inv_ne_zero hd) (hz j)) ee k
  refine ⟨c,hc,?_⟩
  by_cases e : k = i
  · subst k
    simpa only [Change.select,Finset.mem_singleton_self,ite_true] using hk
  simpa only [Change.select,Finset.mem_singleton,ite_eq_right e,M',Function.update_of_ne e] using hk

end Holant.Pauli.Sites.Profile.Diagonal
