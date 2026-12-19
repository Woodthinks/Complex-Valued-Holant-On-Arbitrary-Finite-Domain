import Holant.ScalarToralBlocks
import Holant.ChannelFlagSaturatedAct
import Holant.ClassicalBranchScale

/-! A phase constant on each classical block rescales every classical
branch by the product of its incidence phases. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Pauli.Sites
open Matrix Finset Channel Cook.Directed Assembly Change
open Channel.Saturation Holant.Channel.Filtration.Local
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}

namespace Toral

omit [DecidableEq D] in
theorem phaseOnActive_adjoint {q : Σ v,I v} (z : D → ℝ) :
    (r.phaseOnActive (q := q) z)ᴴ = r.phaseOnActive (q := q) (-z) := by
  simp only [phaseOnActive,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose,Pi.neg_apply,Matrix.mul_assoc]
  exact congrArg (fun f => N.rotated r.Q q * (Matrix.diagonal f * (N.rotated r.Q q)ᴴ))
    (funext fun i => star_angle (z (r.a q i)))

omit [DecidableEq D] in
theorem compatible_read {q : Σ v,I v} {W : N.Profile q} {z : D → ℝ} {a : W.J → ℝ}
    (h : r.compatible W z a) (j : W.J) :
    (W.L.V j)ᴴ * r.phaseOnActive (q := q) z = angleUnit (a j) • (W.L.V j)ᴴ := by
  have hn : r.compatible W (-z) (-a) := fun i x y e => congrArg Neg.neg (h i x y e)
  have he := congrArg Matrix.conjTranspose (r.compatible_action W hn j)
  simpa only [Matrix.conjTranspose_mul,phaseOnActive_adjoint,neg_neg,Matrix.conjTranspose_smul,
    Pi.neg_apply,star_angle] using he

omit [DecidableEq D] in
theorem coordinates_add_phase (w t u : ∀ v,Directions (r.localDirections v)) (v : V) :
    r.coordinatesAt w (t+u) v = Matrix.diagonal
      (fun x : Config (Local I N.Kept v) => ∏ i, angleUnit ((u v i).val (r.a ⟨v,i⟩ (x i)))) *ᵥ
        r.coordinatesAt w t v := by
  funext x
  rw [Matrix.mulVec_diagonal]
  simp only [coordinatesAt,r.read_phased,multiplier,Pi.add_apply]
  have h (i : I v) : ((t v i + u v i).val (r.a ⟨v,i⟩ (x i))) =
      (t v i).val (r.a ⟨v,i⟩ (x i)) + (u v i).val (r.a ⟨v,i⟩ (x i)) := rfl
  simp only [h,angle_add,Finset.prod_mul_distrib]
  ac_rfl

omit [DecidableEq D] in
theorem input_add_phase (w t u : ∀ v,Directions (r.localDirections v)) (v : V) :
    r.updated w (t+u) v =
      kron (fun i : I v => r.phaseOnActive (q := ⟨v,i⟩) (u v i).val) *ᵥ r.updated w t v := by
  let U := fun i : I v => N.rotated r.Q ⟨v,i⟩
  have h (t : ∀ v,Directions (r.localDirections v)) :
      r.updated w t v = kron U *ᵥ r.coordinatesAt w t v :=
    r.in_axes (r.phased (w v) (t v))
  have hd := Channel.Filtration.Positive.kron_diagonal
    (fun (i : I v) (x : N.Kept ⟨v,i⟩) => angleUnit ((u v i).val (r.a ⟨v,i⟩ x)))
  rw [h (t+u),h t,r.coordinates_add_phase w t u v,← hd,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,kron_mul,kron_mul]
  apply congrArg (· *ᵥ r.coordinatesAt w t v)
  apply congrArg kron
  funext i
  change _ = U i * _ * (U i)ᴴ * U i
  rw [Matrix.mul_assoc (U i * _),N.rotated_iso r.Q ⟨v,i⟩,Matrix.mul_one]

end Toral

namespace Selection

variable {W : N.Selection} {F : W.Slots}
  {u : ∀ v,Directions (r.localDirections v)} {b : ∀ q,W.J q → ℝ}

omit [DecidableEq D] in
theorem ket_add_block_phase (w t : ∀ v,Directions (r.localDirections v))
    (h : ∀ v i, r.compatible (W.item ⟨v,i⟩) (u v i).val (b ⟨v,i⟩))
    (v : V) (a : W.LabelsAt v) :
    W.ketAt (r.updated w (t+u)) v a =
      angleUnit (∑ i, b ⟨v,i⟩ (a i)) • W.ketAt (r.updated w t) v a := by
  let U := fun i : I v => r.phaseOnActive (q := ⟨v,i⟩) (u v i).val
  let V' := fun i : I v => ((W.item ⟨v,i⟩).L.V (a i))ᴴ
  let e := Slot.Array.group (W.grids v) a
  let c := fun i : I v => angleUnit (b ⟨v,i⟩ (a i))
  have he : (Slot.Array.chart (W.grids v) a)ᴴ = (kron V').submatrix e id := by
    rw [Slot.Array.chart,Matrix.conjTranspose_submatrix,← kron_star]
  have hm : (kron V').submatrix e id * kron U =
      angleUnit (∑ i, b ⟨v,i⟩ (a i)) • (kron V').submatrix e id := by
    have hmul := Matrix.submatrix_mul (kron V') (kron U) e id id Function.bijective_id
    rw [Matrix.submatrix_id_id] at hmul
    rw [← hmul,kron_mul]
    have hh : (fun i => V' i * U i) = fun i => c i • V' i :=
      funext fun i => r.compatible_read (h v i) (a i)
    rw [hh,angle_sum]
    ext x y
    simp only [Matrix.submatrix_apply,kron,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
      ← Finset.prod_mul_distrib]
    rfl
  change (Slot.Array.chart (W.grids v) a)ᴴ *ᵥ r.updated w (t+u) v =
    angleUnit (∑ i, b ⟨v,i⟩ (a i)) • ((Slot.Array.chart (W.grids v) a)ᴴ *ᵥ r.updated w t v)
  rw [r.input_add_phase,he,Matrix.mulVec_mulVec,hm,Matrix.smul_mulVec]

omit [DecidableEq D] in
theorem block_phase_scale (w t : ∀ v,Directions (r.localDirections v))
    (h : ∀ v i, r.compatible (W.item ⟨v,i⟩) (u v i).val (b ⟨v,i⟩)) :
    W.BranchScale (r.updated w t) (r.updated w (t+u)) :=
  fun v a => ⟨_,Complex.exp_ne_zero _,ket_add_block_phase w t h v a⟩

end Selection
end Holant.Pauli.Sites
