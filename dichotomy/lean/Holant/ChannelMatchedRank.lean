import Holant.ChannelRankStratum
import Holant.MatchedGap

/-! A matched joint state cannot lose rank at a limit where both marginal
ranks persist. This is the rank induction step when adding a position to a
bundle. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel
open Matrix Filter Topology Gauge
open scoped MatrixOrder ComplexOrder

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Nonempty X] [Nonempty Y]

/-- For matched states a stable rank on each marginal gives stable joint
rank. The two marginal ranks are allowed to be less than full. -/
theorem joint_rank_of_matched {A : ℕ → Op (X × Y)} {B : Op (X × Y)}
    (ha : Tendsto A atTop (𝓝 B)) (hp : ∀ n, (A n).PosSemidef)
    (hm : ∀ᶠ n in atTop, Matched (A n))
    (hl : ∀ᶠ n in atTop, (left (A n)).rank = (left B).rank)
    (hr : ∀ᶠ n in atTop, (right (A n)).rank = (right B).rank) :
    ∀ᶠ n in atTop, (A n).rank = B.rank := by
  by_contra hbad
  obtain ⟨ψ,hψ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  have hleft : Continuous (left (X := X) (Y := Y)) := by
    apply continuous_matrix
    intro i j
    exact continuous_finsetSum _ fun _ _ => continuous_id.matrix_elem _ _
  obtain ⟨φ,d,hφ,hd,hLd⟩ := positive_diagonal ((hleft.tendsto B).comp (ha.comp hψ.tendsto_atTop))
    (fun n => left_pos (hp (ψ n))) (hψ.tendsto_atTop.eventually hl)
  let g := ψ ∘ φ
  have hg : Tendsto g atTop atTop := hψ.tendsto_atTop.comp hφ.tendsto_atTop
  obtain ⟨τ,e,hτ,he,hRe⟩ := positive_diagonal
    ((continuous_right.tendsto B).comp (ha.comp hg))
    (fun n => right_pos (hp (g n))) (hg.eventually hr)
  let f := g ∘ τ
  have hf : Tendsto f atTop atTop := hg.comp hτ.tendsto_atTop
  have hs : ∀ᶠ n in atTop, (A (f n)).rank = B.rank := by
    apply rank_persistence (ha.comp hf) (fun n => hp (f n)) (mul_pos hd he)
    filter_upwards [hτ.tendsto_atTop.eventually hLd, hRe, hf.eventually hm] with n nL nR hM
    obtain ⟨UL,p,hUL,hpL⟩ := nL
    obtain ⟨UR,q,hUR,hqR⟩ := nR
    intro V w hV i hi
    let R := A (f n)
    change sand V.val R = diagonal w at hV
    change d * e ≤ trace R * w i
    have hv : (d * e) • R ≤ R * R := hM.square_gap he.le
      (diagonal_square_gap (left_pos (hp (f n))) hUL hpL)
      (diagonal_square_gap (right_pos (hp (f n))) hUR hqR)
    have ht : trace R = 1 := by
      obtain ⟨M,hM⟩ := hM
      change trace (A (f n)) = 1
      rw [← hM,Blocks.rho_trace]
    have hVg := sand_mono V.val hv
    rw [sand_scale,sand_mul,hV,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_smul,
      ← sub_nonneg,Matrix.diagonal_sub,Matrix.nonneg_iff_posSemidef,
      Matrix.posSemidef_diagonal_iff] at hVg
    have hP : (sand V.val R).PosSemidef := (hp (f n)).mul_mul_conjTranspose_same V.val
    have hw := Matrix.posSemidef_diagonal_iff.mp (hV ▸ hP) i
    have hwi : 0 < w i := lt_of_le_of_ne hw hi.symm
    rw [ht,one_mul]
    exact le_of_mul_le_mul_right (sub_nonneg.mp (hVg i)) hwi
  obtain ⟨n,hn⟩ := hs.exists
  exact hbad (φ (τ n)) hn

end Holant.Channel
