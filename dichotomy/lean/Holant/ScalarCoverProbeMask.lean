import Holant.ScalarCoverProbeAction
import Holant.ScalarCoverProbeFrame
import Holant.ScalarCoverProbeMapped

/-! The product of the measured one-port masks is the projection
onto exactly the words of the selected local sector. -/
set_option autoImplicit false
set_option maxHeartbeats 370000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix Channel.Filtration.Controlled Oracle.Chart.Transfer JointFrame
open scoped Classical

variable {K L D I A : Type} [Field K] [Field L] [Fintype D] [DecidableEq D]
  [Fintype I] [DecidableEq I] [Fintype A]

def probeMask (side : Bool) (Q : Matrix D D K) := if side then Qᵀ else Q

theorem probeMask_side (φ : K →+* L) (side : Bool) (Q : Matrix D D K)
    (a : ChartFrame D D L) (P : D → Prop)
    (read : Q.map φ = a.numeric.push (diagonal (fun i => if P i then 1 else 0))) :
    (probeMask side Q).map φ =
      (probeFrame side a).numeric.push (diagonal (fun i => if P i then 1 else 0)) := by
  cases side
  · exact read
  · change (Q.map φ)ᵀ =
      a.numeric.dual.push (diagonal (fun i => if P i then 1 else 0))
    rw [read,BasisMap.push,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.diagonal_transpose,
      ← Matrix.mul_assoc]
    rfl

omit [Fintype D] [DecidableEq I] in
theorem probeMask_project (e : A ↪ (I → D)) (P : I → D → Prop)
    (cover : ∀ x,x ∈ Set.range e ↔ ∀ i,P i (x i)) :
    kron (fun i => diagonal (fun j => if P i j then 1 else 0)) =
      inc L e * (inc L e)ᵀ := by
  ext x y
  change (∏ i,diagonal (fun j => if P i j then (1:L) else 0) (x i) (y i)) = _
  by_cases active : ∀ i,P i (x i)
  · obtain ⟨z,rfl⟩ := (cover x).mpr active
    rw [inc_at]
    by_cases eq : y = e z
    · subst y
      simp [inc,active]
    · have witness : ∃ i,e z i ≠ y i := by
        by_contra! gone
        exact eq (funext gone).symm
      obtain ⟨i,hi⟩ := witness
      have zero : diagonal (fun j => if P i j then (1:L) else 0) (e z i) (y i) = 0 :=
        diagonal_apply_ne _ hi
      rw [Finset.prod_eq_zero (Finset.mem_univ i) zero]
      simp [inc,eq]
  · obtain ⟨i,off⟩ := not_forall.mp active
    have zero : diagonal (fun j => if P i j then (1:L) else 0) (x i) (y i) = 0 := by
      by_cases eq : x i = y i
      · simp [← eq,off]
      exact diagonal_apply_ne _ eq
    rw [Finset.prod_eq_zero (Finset.mem_univ i) zero,Matrix.mul_apply]
    refine (Finset.sum_eq_zero fun z _ => ?_).symm
    have ne : x ≠ e z := fun eq => active ((cover x).mp ⟨z,eq.symm⟩)
    simp [inc,ne]

theorem probeMask_product (φ : K →+* L) (a : I → BasisMap D D L)
    (Q : I → Matrix D D K) (e : A ↪ (I → D)) (P : I → D → Prop)
    (cover : ∀ x,x ∈ Set.range e ↔ ∀ i,P i (x i))
    (read : ∀ i,(Q i).map φ = (a i).push (diagonal (fun j => if P i j then 1 else 0))) :
    (kron Q).map φ = (BasisMap.product a).push (inc L e * (inc L e)ᵀ) := by
  rw [← probeMask_project e P cover]
  change (kron Q).map φ = kron (fun i => (a i).u) * _ * kron (fun i => (a i).v)
  rw [kron_mul,kron_mul]
  ext x y
  simp only [kron,Matrix.of_apply,Matrix.map_apply,map_prod]
  exact Finset.prod_congr rfl fun i _ =>
    congrArg (fun X : Matrix D D L => X (x i) (y i)) (read i)

end Holant.Oracle.Chart.Weyl
