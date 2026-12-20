import Holant.ScalarCoverProbeRay
import Holant.ScalarCoverProbeLift

/-! A proportionality test after projecting the ket onto one row.
Only that row of the operator needs an integral representative.
Diagonal factors on the spectator positions cancel in the test. -/
set_option autoImplicit false
set_option maxHeartbeats 280000
noncomputable section

namespace Holant.Oracle.Chart.Weyl.ProbeRay
open Matrix Channel.Filtration.Controlled Oracle.Chart.Transfer
open scoped Classical

variable {K L D A : Type} [Field K] [Field L] [Fintype A] [DecidableEq A]
  [Fintype D] [DecidableEq D]

omit [DecidableEq A] in
theorem diagonal (h : A → Kˣ) (M : Matrix A A K)
    (same : ∀ i j,M i j ≠ 0 → h i = h j) (f : A → K) :
    let g := fun i => (h i).val * f i
    ProbeRay g (M *ᵥ g) ↔ ProbeRay f (M *ᵥ f) := by
  let scale (u : A → K) := fun i => (h i).val * u i
  have inj : Function.Injective scale := by
    intro u v eq
    exact funext fun i => mul_left_cancel₀ (h i).ne_zero (congrFun eq i)
  have zero : scale 0 = 0 := by
    funext i
    exact mul_zero _
  have smul (c : K) : scale (c • f) = c • scale f := by
    funext i
    exact mul_left_comm _ _ _
  have act : M *ᵥ scale f = scale (M *ᵥ f) := by
    funext i
    change (∑ j,M i j * ((h j).val * f j)) = (h i).val * ∑ j,M i j * f j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : M i j = 0
    · rw [hi,zero_mul,zero_mul,mul_zero]
    · rw [same i j hi,mul_left_comm]
  change ProbeRay (scale f) (M *ᵥ scale f) ↔ _
  rw [act]
  unfold ProbeRay
  have live : scale f ≠ 0 ↔ f ≠ 0 := by
    rw [ne_eq,← zero,inj.eq_iff,zero]
  simp only [live,← smul,inj.eq_iff]

theorem embedded (e : A ↪ D) (M : Matrix A A K) (x : D → K) :
    let P := inc K e * (inc K e)ᵀ
    let T := inc K e * M * (inc K e)ᵀ
    ProbeRay (P *ᵥ x) (T *ᵥ x) ↔ ProbeRay (x ∘ e) (M *ᵥ (x ∘ e)) := by
  have pull : (inc K e)ᵀ *ᵥ x = x ∘ e := by
    ext i
    simp [inc,Matrix.mulVec,dotProduct]
  dsimp only
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,pull]
  exact mulVec_iff _ _ (inc_left e)

theorem transported (φ : K →+* L) (B : BasisMap D D L)
    (P T : Matrix D D K) (x : D → K) (A M : Matrix D D L)
    (f : D → L) (a b : L) (ha : a ≠ 0) (hb : b ≠ 0)
    (readP : P.map φ = B.push A)
    (readT : T.map φ = b • B.push M)
    (letter : φ ∘ x = a • (B.u *ᵥ f)) :
    ProbeRay (P *ᵥ x) (T *ᵥ x) ↔ ProbeRay (A *ᵥ f) (M *ᵥ f) := by
  have map (N : Matrix D D K) : φ ∘ (N *ᵥ x) = N.map φ *ᵥ (φ ∘ x) := by
    ext i
    simp only [Function.comp_apply,Matrix.mulVec,dotProduct,Matrix.map_apply,map_sum,map_mul]
  rw [← map_iff φ,map,map,readP,readT,letter,Matrix.mulVec_smul,Matrix.mulVec_smul,
    Matrix.smul_mulVec,smul_smul,Matrix.mulVec_mulVec,BasisMap.push_u,
    Matrix.mulVec_mulVec,BasisMap.push_u,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    scaled ha (mul_ne_zero ha hb)]
  exact mulVec_iff _ _ B.vu

end Holant.Oracle.Chart.Weyl.ProbeRay
