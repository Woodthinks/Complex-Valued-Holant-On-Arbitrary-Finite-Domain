import Holant.ClassicalRouteSelectedNative
import Holant.ClassicalRouteReverseCoefficients

/-! The normalized coefficient of an arbitrarily long pure prefix
and its inverse lift by multiplying the corresponding local paired
coefficients in traversal order. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Chart.Transfer

open Matrix Pauli.Slot.Toral
open scoped Classical ComplexOrder

variable {X Y Z K : Type} [Fintype X] [Fintype Y] [Fintype Z] [Field K]
  [DecidableEq X] [Nonempty X] [DecidableEq Y] [Nonempty Y] [DecidableEq Z] {v : Descent.Place K}

theorem Along.normalized_path_mul {M : Matrix X Y ℂ} {N : Matrix Y Z ℂ}
    {M' : Matrix X Y K} {N' : Matrix Y Z K} (hM : Proportional M) (hN : Proportional N)
    (m : Along v ((normFactor M)⁻¹ • M) M') (n : Along v ((normFactor N)⁻¹ • N) N') :
    Along v ((normFactor (M * N))⁻¹ • (M * N)) (M' * N') := by
  have e : normFactor (M*N) = normFactor M * normFactor N := by
    apply factor_value
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc N,hN.factor.2.1,
      Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,hM.factor.2.1,smul_smul,mul_comm]
  have h := m.mul n
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,← mul_inv,← e] at h
  exact h

end Holant.Oracle.Chart.Transfer

namespace Holant.Pauli.Sites.Selection

open Matrix Cook.Directed Change Slot.Toral Oracle.Chart.Transfer
open scoped Classical ComplexOrder

variable {α D V K : Type} [Fintype α] [DecidableEq α] [Fintype D] [Nonempty D]
  {G : Bundle α} {S : Set (Gate G D)} [Fintype V] {I : V → Type}
  [∀ w,Fintype (I w)] [∀ w,DecidableEq (I w)] [Field K] {v : Descent.Place K}
  {N : Sites S I (fun _ => D)} {W : N.Selection} {f : ∀ v, Config (Local I (fun _ => D) v) → ℂ}

theorem Wire.normalized_lifts {a b : W.Point} {T : Matrix (SpaceAt a) (SpaceAt b) ℂ} (w : W.Wire a b T) :
    ∃ A B, Along v ((normFactor T)⁻¹ • T) A ∧ Along v Tᴴ B := by
  let R : Matrix (SpaceAt a) (SpaceAt b) v.A := Matrix.of fun i j => if HEq i j then 1 else 0
  have hr : R.map v.A.subtype = T := by
    ext i j
    simp only [R,Matrix.map_apply,Matrix.of_apply,apply_ite,map_one,map_zero,w.delta]
    by_cases h : HEq i j <;> simp [h]
  have dual : Tᴴ = Tᵀ := by
    ext i j
    simp only [Matrix.conjTranspose_apply,Matrix.transpose_apply,w.delta,apply_ite,star_one,star_zero]
    by_cases h : HEq j i <;> simp [h]
  have hn : normFactor T = 1 := factor_value (by rw [dual,w.mul_transpose.1,one_smul])
  rw [hn,inv_one,one_smul,dual]
  exact ⟨R.map v.reduce,Rᵀ.map v.reduce,⟨R,hr,rfl⟩,
    ⟨Rᵀ,congrArg Matrix.transpose hr,rfl⟩⟩

theorem Leap.normalized_lifts (hf : W.Flat f)
    (pureLift : ∀ u (a : W.LabelsAt u) (c : ℂ)
      (h : Change.Ready (D := W.Row u a) (c • W.ketAt f u a)) (i j : W.Positions u)
      (_bond : h.Bond i j) (Q : Change.Paired (D := W.Row u a) (c • W.ketAt f u a) i j),
      ∃ F R, Along v ((normFactor Q.W)⁻¹ • Q.W) F ∧ Along v Q.Wᴴ R)
    {a b : W.Point} {T : Matrix (SpaceAt a) (SpaceAt b) ℂ} (t : W.Leap f a b T) :
    ∃ A B, Along v ((normFactor T)⁻¹ • T) A ∧ Along v Tᴴ B := by
  cases t with
  | @pair u a c h i j bond Q z wireMap wire =>
    obtain ⟨F,R,hF,hR⟩ := pureLift u a c h i j bond Q
    obtain ⟨A,B,hA,hB⟩ := wire.normalized_lifts (v := v)
    let M : Matrix (SpaceAt (W.point u a i)) (SpaceAt (W.point u a j)) ℂ := Q.W
    let F' : Matrix (SpaceAt (W.point u a i)) (SpaceAt (W.point u a j)) K := F
    let R' : Matrix (SpaceAt (W.point u a j)) (SpaceAt (W.point u a i)) K := R
    change Along v ((normFactor M)⁻¹ • M) F' at hF
    change Along v Mᴴ R' at hR
    have pure : Proportional M := hf.proportional a h bond Q
    refine ⟨F' * A,B * R',hF.normalized_path_mul pure (hf.passage wire.passage) hA,?_⟩
    change Along v (M * wireMap)ᴴ _
    rw [Matrix.conjTranspose_mul]
    exact hB.mul hR

theorem Leap.projective_lifts (hf : W.Flat f)
    (pureLift : ∀ u (a : W.LabelsAt u) (c : ℂ)
      (h : Change.Ready (D := W.Row u a) (c • W.ketAt f u a)) (i j : W.Positions u)
      (_bond : h.Bond i j) (Q : Change.Paired (D := W.Row u a) (c • W.ketAt f u a) i j),
      ∃ s : ℂ, ∃ F R, s ≠ 0 ∧ Along v ((normFactor (s • Q.W))⁻¹ • (s • Q.W)) F ∧ Along v (s • Q.W)ᴴ R)
    {a b : W.Point} {T : Matrix (SpaceAt a) (SpaceAt b) ℂ} (t : W.Leap f a b T) :
    ∃ s : ℂ, ∃ A B, s ≠ 0 ∧ Along v ((normFactor (s • T))⁻¹ • (s • T)) A ∧ Along v (s • T)ᴴ B := by
  cases t with
  | @pair u a c h i j bond Q z wireMap wire =>
    obtain ⟨s,F,R,hs,hF,hR⟩ := pureLift u a c h i j bond Q
    obtain ⟨A,B,hA,hB⟩ := wire.normalized_lifts (v := v)
    let M : Matrix (SpaceAt (W.point u a i)) (SpaceAt (W.point u a j)) ℂ := Q.W
    let F' : Matrix (SpaceAt (W.point u a i)) (SpaceAt (W.point u a j)) K := F
    let R' : Matrix (SpaceAt (W.point u a j)) (SpaceAt (W.point u a i)) K := R
    change Along v ((normFactor (s • M))⁻¹ • (s • M)) F' at hF
    change Along v (s • M)ᴴ R' at hR
    have prop : Proportional M := hf.proportional a h bond Q
    have e : s • (M * wireMap) = (s • M) * wireMap := by rw [Matrix.smul_mul]
    refine ⟨s,F' * A,B * R',hs,?_,?_⟩
    · rw [e]
      exact hF.normalized_path_mul (prop.scale hs) (hf.passage wire.passage) hA
    · rw [e,Matrix.conjTranspose_mul]
      exact hB.mul hR

theorem Travel.normalized_lifts (hf : W.Flat f)
    (localLift : ∀ {a b : W.Point} {T : Matrix (SpaceAt a) (SpaceAt b) ℂ}, W.Leap f a b T →
      ∃ A B, Along v ((normFactor T)⁻¹ • T) A ∧ Along v Tᴴ B)
    {a b : W.Point} {T : Matrix (SpaceAt a) (SpaceAt b) ℂ} (h : W.Travel f a b T) :
    ∃ A B, Along v ((normFactor T)⁻¹ • T) A ∧ Along v Tᴴ B := by
  induction h with
  | refl a =>
    have h : normFactor (1 : Matrix (SpaceAt a) (SpaceAt a) ℂ) = 1 := factor_value (by simp)
    exact ⟨1,1,by rw [h,inv_one,one_smul]; exact Along.one,
      by rw [Matrix.conjTranspose_one]; exact Along.one⟩
  | cons step tail ih =>
    obtain ⟨A,B,ha,hb⟩ := localLift step
    obtain ⟨C,D,hc,hd⟩ := ih
    refine ⟨A * C,D * B,ha.normalized_path_mul (step.proportional hf) (tail.proportional hf) hc,?_⟩
    rw [Matrix.conjTranspose_mul]
    exact hd.mul hb

theorem Travel.projective_lifts (hf : W.Flat f)
    (localLift : ∀ {a b : W.Point} {T : Matrix (SpaceAt a) (SpaceAt b) ℂ}, W.Leap f a b T →
      ∃ s : ℂ, ∃ A B, s ≠ 0 ∧ Along v ((normFactor (s • T))⁻¹ • (s • T)) A ∧ Along v (s • T)ᴴ B)
    {a b : W.Point} {T : Matrix (SpaceAt a) (SpaceAt b) ℂ} (h : W.Travel f a b T) :
    ∃ s : ℂ, ∃ A B, s ≠ 0 ∧ Along v ((normFactor (s • T))⁻¹ • (s • T)) A ∧ Along v (s • T)ᴴ B := by
  induction h with
  | refl a =>
    have h : normFactor (1 : Matrix (SpaceAt a) (SpaceAt a) ℂ) = 1 := factor_value (by simp)
    exact ⟨1,1,1,one_ne_zero,by simpa only [one_smul,h,inv_one] using (Along.one (v := v) (A := SpaceAt a)),
      by simpa only [one_smul,Matrix.conjTranspose_one] using (Along.one (v := v) (A := SpaceAt a))⟩
  | @cons a b c M N step tail ih =>
    obtain ⟨s,A,B,hs,ha,hb⟩ := localLift step
    obtain ⟨t,C,D,ht,hc,hd⟩ := ih
    have e : (s*t) • (M*N) = (s • M) * (t • N) := by
      rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    refine ⟨s*t,A*C,D*B,mul_ne_zero hs ht,?_,?_⟩
    · rw [e]
      exact ha.normalized_path_mul ((step.proportional hf).scale hs) ((tail.proportional hf).scale ht) hc
    · rw [e,Matrix.conjTranspose_mul]
      exact hd.mul hb

theorem liftMap_projective_invariant {a b : W.Point} (T : Matrix (SpaceAt a) (SpaceAt b) ℂ)
    {s : ℂ} (hs : s ≠ 0) : W.liftMap (s • T) = W.liftMap T := by
  simp only [liftMap,embedded,action_scale hs]

theorem ActualRow.closed_residue_native_of_leaps (hf : W.Flat f) {x : W.Point}
    {U : Matrix D (SpaceAt x × SpectatorAt x) K} {Q : Matrix (SpaceAt x × SpectatorAt x) D K}
    (hU : Along v (spinChart x) U) (hQ : Along v (spinChart x)ᴴ Q) (reciprocal : Q * U = 1)
    (spectatorUnit : (Fintype.card (SpectatorAt x) : K) ≠ 0) (spinUnit : (Fintype.card (SpaceAt x) : K) ≠ 0)
    {A : ClassicalSum.Cycle.MapOn (D × D) ℂ} {T : ClassicalSum.Cycle.MapOn (D × D) K}
    (h : W.ActualRow f x x A) (actual : Along v A T)
    (localLift : ∀ {a b : W.Point} {T : Matrix (SpaceAt a) (SpaceAt b) ℂ}, W.Leap f a b T →
      ∃ s : ℂ, ∃ A B, s ≠ 0 ∧ Along v ((normFactor (s • T))⁻¹ • (s • T)) A ∧ Along v (s • T)ᴴ B) :
    Nonempty (ClosedNativeReturn T) := by
  rcases h with ⟨M,travel,rfl⟩|rfl
  · obtain ⟨s,M',N',hs,hm,hn⟩ := travel.projective_lifts hf localLift
    have e := liftMap_projective_invariant M hs
    have h' : Along v (W.liftMap (s • M)) T := by rw [e]; exact actual
    obtain ⟨model,_⟩ := liftMap_residue_native hU hQ reciprocal spectatorUnit spinUnit
      ((travel.proportional hf).scale hs) hm hn h'
    exact ⟨model⟩
  · obtain ⟨model,_⟩ := reset_residue_native hU hQ reciprocal spectatorUnit spinUnit actual
    exact ⟨model⟩

end Holant.Pauli.Sites.Selection
