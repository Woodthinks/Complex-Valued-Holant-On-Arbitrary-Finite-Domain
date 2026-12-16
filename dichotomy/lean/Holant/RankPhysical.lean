import Holant.RankFields

/-!
# A physical identity

The reset is obtained by a single positive-power grid. It fixes the
image of V and has all its columns in that image. The auxiliary extension
which justifies the grid is eliminated from the statement.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Rank
open Holant.Interpolation Matrix
variable {D : Type} [Fintype D] [DecidableEq D]
variable {P V N Z : Mat D} {K : IntermediateField ℚ ℂ} {p : D × D}

omit [DecidableEq D] in
theorem reset_eq (hr : V.rank ≤ (V*N*V).rank)
    (hg : V*N*V * Z * (V*N*V) = V*N*V) : V*N*V * Z * V = V := by
  have e : LinearMap.range (V*N*V).mulVecLin = LinearMap.range V.mulVecLin := by
    rw [Matrix.mul_assoc] at hr ⊢
    exact range_equal hr
  apply Matrix.mulVec_injective
  funext v
  have hv : V *ᵥ v ∈ LinearMap.range (V*N*V).mulVecLin := by
    rw [e]
    exact ⟨v,rfl⟩
  obtain ⟨x,hx⟩ := hv
  change (V*N*V) *ᵥ x = V *ᵥ v at hx
  rw [← Matrix.mulVec_mulVec,← hx,Matrix.mulVec_mulVec,hg]

theorem reset (S : Set (Mat D)) (hm : V*N ∈ S) (hv : Within K V) (hn : Within K N)
    (he : N p.1 p.2 ≠ 0) (hr : V.rank ≤ (V*N*V).rank) :
    ∃ Q : Mat D, Within K Q ∧ Q * Q = Q ∧ Q * V = V ∧ (∃ H, Q = V * H) ∧
      Step S (V*N) Q := by
  obtain ⟨Z,hZ,hz⟩ := within_retract (within_mul (within_mul hv hn) hv)
  obtain ⟨G,hg⟩ := retract_matrix V
  let L := lift V G p N
  have hu : IsUnit L := lift_unit hg he hr
  have ha : Agrees V L (V*N) :=
    ⟨N*V,(lift_action hg _ N).trans (Matrix.mul_assoc _ _ _),Matrix.mul_assoc _ _ _⟩
  let H := Z * V * N
  let Q := V * H
  have hq : L * Q = V * N := by
    rw [show Q = V * H from rfl,ha.action]
    change V*N*(V*(Z*V*N)) = V*N
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,reset_eq hr hZ]
  have eq : Q * V = V := by
    apply hu.mul_left_cancel
    rw [← Matrix.mul_assoc,hq]
    exact (lift_action hg p N).symm
  exact ⟨Q,within_mul hv (within_mul (within_mul hz hv) hn),by
    change Q * (V * H) = V * H
    rw [← Matrix.mul_assoc,eq],eq,⟨H,rfl⟩,inverse_step S hm hu ha N hq⟩

theorem physical (R : Submonoid (Mat D)) (hs : ∀ M ∈ R, Within K M)
    (hp : P*P = P) (hn : P ≠ 0) (hc : tab P ∈ cone (tab '' (R : Set (Mat D))))
    (hv : V ∈ R) (ht : Through P V) (hr : V.rank = P.rank) :
    ∃ B ∈ R, ∃ Q : Mat D, Within K Q ∧ Q * Q = Q ∧ Q * V = V ∧ (∃ H, Q = V * H) ∧
      Step (R : Set (Mat D)) B Q := by
  obtain ⟨p,he⟩ := some_entry hn
  obtain ⟨N,h₁,h₂,h₃⟩ := good_exists hp ht he hc
  have h := R.mul_mem hv h₁
  exact ⟨V*N,h,reset _ h (hs V hv) (hs N h₁) h₃ (hr.le.trans (through_rank hp h₂))⟩

end Holant.Rank
