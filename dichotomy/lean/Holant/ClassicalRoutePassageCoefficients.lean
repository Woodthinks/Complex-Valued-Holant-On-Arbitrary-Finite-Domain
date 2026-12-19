import Holant.ClassicalRouteLoopCoefficients

/-! The reference powers intertwine each pure one-period passage in
the original slot coordinates, up to a nonzero scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed
open Holant.Pauli.Route Holant.ClassicalSum.Cycle.Transition Slot.Toral
open scoped Classical ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {he : ∀ p, N.e p = Equiv.refl D}

omit [DecidableEq D] in
theorem liftMap_mul {x y z : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}
    {T : Matrix (SpaceAt y) (SpaceAt z) ℂ} (hM : Proportional M) (hT : Proportional T) :
    W.liftMap (M*T) = W.liftMap M * W.liftMap T := by
  rw [liftMap,liftMap,liftMap,C_mul_C,← Matrix.conjTranspose_mul,W.embedded_comp hM hT]

omit [DecidableEq D] in
theorem liftMap_rect_projective {x y : W.Point} {M T : Matrix (SpaceAt x) (SpaceAt y) ℂ}
    (hM : Proportional M) (hT : Proportional T) (h : W.liftMap M = W.liftMap T) :
    ∃ c : ℂ,c ≠ 0 ∧ T = c • M := by
  have hsq : W.liftMap (M*Mᴴ) = W.liftMap (T*Mᴴ) := by
    rw [liftMap_mul hM hM.adjoint,liftMap_mul hT hM.adjoint,h]
  obtain ⟨c,hc,he⟩ := liftMap_projective (hM.mul hM.adjoint) hsq
  have e := congrArg (fun A : Op (SpaceAt x) => A*M) he
  simp only [Matrix.mul_assoc,Matrix.smul_mul,hM.factor.2.2,Matrix.mul_smul,Matrix.mul_one] at e
  rw [smul_comm c (normFactor M)] at e
  exact ⟨c,hc,smul_right_injective _ hM.factor.1.ne' e⟩

theorem Schedule.passage_coefficients (H : Pauli.Physical S) (hf : W.Flat f)
    (hs : ∀ p, SupportOf (marginal I (fun _ => D) f p) (N.active p))
    {x : W.Formal} (s : Schedule W he x x) {scale : ℕ} (hscale : 0 < scale)
    (w : Periodic S (W.edgePlacement x) (W.edgeSectors x) (s.rows H hf).relation scale)
    {i j : Labels x} {U : Op (SpaceAt (pointAt x i))} {V : Op (SpaceAt (pointAt x j))}
    {M : Matrix (SpaceAt (pointAt x i)) (SpaceAt (pointAt x j)) ℂ}
    (hi : 1 < (W.edgeSectors x i).rank) (hj : 1 < (W.edgeSectors x j).rank)
    (hU : Proportional U) (hV : Proportional V) (hM : Proportional M)
    (h : (s.rows H hf).relation i j (W.liftMap M))
    (hUi : w.reference i = W.liftMap U) (hVj : w.reference j = W.liftMap V)
    {e : ℕ} (he' : 0 < e) :
    ∃ c : ℂ,c ≠ 0 ∧ U ^ (w.power*e) * M = c • (M * V ^ (w.power*e)) := by
  let q := Route.length (Fintype.card (D × D))
  have hq : 0 < q := Route.length_pos _
  let F := (s.rows H hf).close
  have htot := s.rows_total H hf hs
  let P := W.edgeSectors_sectors x
  let L := F.cut H P htot.1 htot.2
  have h₁ : L.Reference q i (w.reference i) := by
    refine ⟨hi,w.closed i,?_⟩
    rw [hUi]
    exact ⟨_,W.embedded_step (x := pointAt x i) (y := pointAt x i) hU⟩
  have h₂ : L.Reference q j (w.reference j) := by
    refine ⟨hj,w.closed j,?_⟩
    rw [hVj]
    exact ⟨_,W.embedded_step (x := pointAt x j) (y := pointAt x j) hV⟩
  have e₀ := F.passage_equation H P htot.1 htot.2 w i j h hq hq h₁ h₂
  have e₁ (n : ℕ) : ((w.reference i) ^ w.power) ^ n * W.liftMap M =
      W.liftMap M * ((w.reference j) ^ w.power) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_succ,Matrix.mul_assoc,e₀,← Matrix.mul_assoc,ih,Matrix.mul_assoc]
  have e₂ := e₁ e
  have hn := Nat.mul_pos (w.positive hscale) he'
  rw [← pow_mul,← pow_mul,hUi,hVj,liftMap_pow hU hn,liftMap_pow hV hn,
    ← liftMap_mul (hU.pow _) hM,← liftMap_mul hM (hV.pow _)] at e₂
  exact liftMap_rect_projective (hM.mul (hV.pow _)) ((hU.pow _).mul hM) e₂.symm

end Holant.Pauli.Sites.Selection
