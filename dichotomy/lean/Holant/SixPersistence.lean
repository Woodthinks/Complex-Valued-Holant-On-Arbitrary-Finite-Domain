import Holant.SixFloor
import Holant.SixBend

/-! A local rank gap for a two-copy exchange. The two single-wire
ranks at the limit must be full only in the occupied coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {n : ℕ} {a b c : Fin n → ℕ} {X Y Z : Type}


open Filter Topology
variable [Fintype X]

def jointFlat (T : Op (X × X)) := flat T * (flat T)ᴴ

theorem joint_rank (T : Op (X × X)) : (right (jointFlat T)).rank = (network T).rank := by
  have he : right (jointFlat T) = (network T)ᵀ * (network T)ᵀᴴ := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [right,jointFlat,flat,Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fintype.sum_prod_type,network,Matrix.transpose_apply]
    exact Finset.sum_comm
  rw [he,Matrix.rank_self_mul_conjTranspose,Matrix.rank_transpose]

omit [Fintype X] in
theorem continuous_flat : Continuous (flat (X := X) (Y := X)) := by
  apply continuous_matrix
  intro i j
  exact continuous_id.matrix_elem _ _

theorem continuous_joint : Continuous (jointFlat (X := X)) :=
  continuous_flat.matrix_mul continuous_flat.matrix_conjTranspose

theorem continuous_first : Continuous (left (X := X) (Y := X × X)) := by
  apply continuous_matrix
  intro i j
  exact continuous_finsetSum _ fun _ _ => continuous_id.matrix_elem _ _

variable [DecidableEq X] [Nonempty X]

theorem local_rank {T : ℕ → Op (X × X)} {U : Op (X × X)}
    (ht : Tendsto T atTop (𝓝 U)) (hp : ∀ k, Passes (jointFlat (T k)))
    (ha : ((flat U)ᴴ * flat U).PosDef) (hb : (left (jointFlat U)).PosDef) :
    ∀ᶠ k in atTop, (network (T k)).rank = (network U).rank := by
  by_contra hh
  obtain ⟨ψ,hψ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hh)
  have he := ht.comp hψ.tendsto_atTop
  have hf := ((continuous_flat.matrix_conjTranspose.matrix_mul continuous_flat).tendsto _).comp he
  obtain ⟨φ,d,hφ,hd,hf'⟩ := lower_subsequence hf
    (fun k => Matrix.posSemidef_conjTranspose_mul_self _) ha
  have hc := ((continuous_first.comp continuous_joint).tendsto _).comp
    (he.comp hφ.tendsto_atTop)
  obtain ⟨τ,e,hτ,he',hc'⟩ := lower_subsequence hc
    (fun k => left_pos (Matrix.posSemidef_self_mul_conjTranspose _)) hb
  let g := (ψ ∘ φ) ∘ τ
  have hg := he.comp (hφ.tendsto_atTop.comp hτ.tendsto_atTop)
  have hl : Tendsto (fun k => right (jointFlat (T (g k)))) atTop (𝓝 (right (jointFlat U))) :=
    ((continuous_right.comp continuous_joint).tendsto _).comp hg
  have hq : ∀ᶠ k in atTop, (right (jointFlat (T (g k)))).rank =
      (right (jointFlat U)).rank := by
    apply rank_persistence hl
      (fun _ => right_pos (Matrix.posSemidef_self_mul_conjTranspose _)) (mul_pos hd he')
    filter_upwards [hc',hτ.tendsto_atTop.eventually hf'] with k hk hw
    intro V p hV i hi
    rw [right_trace]
    exact pass_gap (hp _) (Matrix.posSemidef_self_mul_conjTranspose _) hd.le
      (gram_gap _ hw) hk V p hV i hi
  obtain ⟨k,hk⟩ := hq.exists
  rw [joint_rank,joint_rank] at hk
  exact hbad (φ (τ k)) hk

end Holant.Six
