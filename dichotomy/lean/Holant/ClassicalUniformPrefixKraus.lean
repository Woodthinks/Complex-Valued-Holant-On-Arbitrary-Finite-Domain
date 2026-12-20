import Holant.ClassicalAnchor
import Holant.MatchedCompression
import Holant.ClassicalRanks

/-! A nonzero column in each sector of the matched density. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.MatchedSpace
open Matrix Channel
open scoped Classical MatrixOrder ComplexOrder

variable {X Y : Type} [Fintype X] [Fintype Y] (M : Blocks X Y)

theorem block_kraus (s : M.BC) : block M s.1 * M.kraus s = M.kraus s := by
  rw [M.kraus_outer,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_smul]
  congr 1
  let t : M.AB := ⟨s.1,a,s.2.1⟩
  let B := vecMulVec (M.L.vec t) (M.R.vec ⟨s.1,a,s.2.2⟩)
  have h : M.L.unit t t * B = B := by
    rw [Frame.unit]
    simp [B,Matrix.vecMulVec_mul_vecMulVec,M.L.orth]
  have eq := congrArg (fun Q => Q * B) (block_unit M t)
  rw [Matrix.mul_assoc,h] at eq
  exact eq

theorem kraus_ne_zero (s : M.BC) : M.kraus s ≠ 0 := by
  intro zero
  let z : M.BC → ℂ := fun i => if i = s then 1 else 0
  have h : ∀ x y,(∑ i,M.kraus i x y * z i) = (0 : X → ℂ) x * (0 : Y → ℂ) y := by
    intro x y
    simp [z,zero]
  obtain ⟨a⟩ := amplitude_nonempty (M.eta s.1)
  have eq := read_pair M h s.1 a a s.2.1 s.2.2
  apply scale_ne M s.1 a s.2.1 s.2.2
  simpa [coeffL,z] using eq.symm

theorem kraus_mem (s : M.BC) :
    (fun p : X × Y => M.kraus s p.1 p.2) ∈ LinearMap.range M.rho.mulVecLin := by
  let V := Matrix.of fun (p : X × Y) i => M.kraus i p.1 p.2
  have eq : M.rho = V * Vᴴ := by
    ext a b
    simp only [Blocks.rho,choi,V,Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [eq,gram_image]
  refine ⟨fun i => if i = s then 1 else 0,?_⟩
  funext p
  simp [Matrix.mulVec,dotProduct,V]

theorem block_nonempty : Nonempty (Fin M.n) := amplitude_nonempty M.p

theorem block_of_right_rank_one [DecidableEq X]
    (leftFull : (left M.rho).PosDef) (small : (right M.rho).rank ≤ 1) (i : Fin M.n) :
    block M i = 1 := by
  rw [right_rank] at small
  have sub := Fintype.card_le_one_iff_subsingleton.mp small
  have same (j : Fin M.n) : j = i := by
    obtain ⟨a⟩ := amplitude_nonempty (M.eta i)
    obtain ⟨b⟩ := amplitude_nonempty (M.theta i)
    obtain ⟨c⟩ := amplitude_nonempty (M.eta j)
    obtain ⟨d⟩ := amplitude_nonempty (M.theta j)
    exact congrArg Sigma.fst (sub.elim (⟨j,c,d⟩ : M.AC) ⟨i,a,b⟩)
  have sum := block_sum M leftFull
  rw [Finset.sum_eq_single i (fun j _ wrong => (wrong (same j)).elim)
    (fun absent => (absent (Finset.mem_univ _)).elim)] at sum
  exact sum

end Holant.Pauli.MatchedSpace
