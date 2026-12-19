import Holant.MachineTransportIncidence
import Holant.MachineFrameGauge
import Holant.MachineCut

/-! The trace projector identifies the simple-component projectors without
choosing an order for the recovered matrix units. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Oracle.Chart.Pieces
open Matrix
open scoped Classical

variable {I J X K : Type} [Fintype I] [Fintype J] [Fintype X] [DecidableEq X] [Field K]
  {A : I → Type} {B : J → Type} [∀ i, Fintype (A i)] [∀ j, Fintype (B j)]
  [∀ i, DecidableEq (A i)] [∀ j, DecidableEq (B j)]
  [∀ i, Nonempty (A i)] [∀ j, Nonempty (B j)]
  {U : ∀ i, A i → A i → Matrix X X K} {V : ∀ j, B j → B j → Matrix X X K} {m : I → ℕ} {n : J → ℕ}

omit [Fintype I] [DecidableEq X] [∀ i, Nonempty (A i)] in
theorem block_mul_unit (h : Pieces U m) (i j : I) (a b : A j) :
    block U i * U j a b = if i = j then U j a b else 0 := by
  by_cases he : i = j
  · subst j
    simp [block,Matrix.sum_mul,h.unit]
  · simp [block,Matrix.sum_mul,h.cross _ _ he,he]

omit [Fintype I] [DecidableEq X] [∀ i, Nonempty (A i)] in
theorem unit_mul_block (h : Pieces U m) (i j : I) (a b : A j) :
    U j a b * block U i = if i = j then U j a b else 0 := by
  by_cases he : i = j
  · subst j
    simp [block,Matrix.mul_sum,h.unit]
  · simp [block,Matrix.mul_sum,h.cross _ _ (Ne.symm he),he]

omit [Fintype I] [DecidableEq X] in
theorem block_resolution (h : Pieces U m) : Cut (block U) := by
  refine ⟨fun i => ?_,fun i j he => ?_,fun i hz => ?_⟩
  · rw [show block U i * block U i = ∑ a, block U i * U i a a by simp [block,Matrix.mul_sum]]
    simp only [block_mul_unit h,ite_true]
    rfl
  · rw [show block U i * block U j = ∑ a, block U i * U j a a by simp [block,Matrix.mul_sum]]
    simp only [block_mul_unit h,he,ite_false,Finset.sum_const_zero]
  · obtain ⟨a⟩ := (inferInstance : Nonempty (A i))
    have e := block_mul_unit h i i a a
    rw [hz,Matrix.zero_mul,ite_eq_left rfl] at e
    exact h.good i (by simpa [← e] using (h.trace i a a).symm)

omit [Fintype I] [∀ i, Nonempty (A i)] in
theorem block_commutes (h : Pieces U m) (i : I) {Z : Matrix X X K} (hz : Z ∈ Space (entries U)) :
    Commute (block U i) Z := by
  unfold Space at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨j,a,b⟩,rfl⟩ := hz
    exact ((block_mul_unit h i j a b).trans (unit_mul_block h i j a b).symm)
  | zero => show block U i * 0 = 0 * block U i; rw [Matrix.mul_zero,Matrix.zero_mul]
  | add a b _ _ ha hb => exact ha.add_right hb
  | smul z a _ ha => exact ha.smul_right z

omit [∀ i, Nonempty (A i)] in
theorem unit_sum_fixes (h : Pieces U m) {Z : Matrix X X K} (hz : Z ∈ Space (entries U)) :
    (∑ i, block U i) * Z = Z := by
  unfold Space at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨j,a,b⟩,rfl⟩ := hz
    simp [Matrix.sum_mul,block_mul_unit h,entries]
  | zero => simp
  | add a b _ _ ha hb => rw [Matrix.mul_add,ha,hb]
  | smul z a _ ha => rw [Matrix.mul_smul,ha]

omit [Fintype I] [Fintype X] [DecidableEq X] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)] in
theorem block_in_span (i : I) : block U i ∈ Space (entries U) :=
  Submodule.sum_mem _ (fun a _ => marked (P := entries U) ⟨i,a,a⟩)

omit [DecidableEq X] [∀ i, Nonempty (A i)] [∀ j, Nonempty (B j)] in
theorem same_space (h : Pieces U m) (g : Pieces V n) (he : Pieces.normalized U m = Pieces.normalized V n) :
    Space (entries U) = Space (entries V) := by
  have characterize (Z : Matrix X X K) :
      Z ∈ Space (entries U) ↔ readPair (Pieces.normalized U m) Z = Z := by
    refine ⟨fun hz => by rw [as_kernel]; exact restore h.pairing hz,fun hz => ?_⟩
    exact ((h.projected Z Z).mpr hz.symm).1
  have characterize' (Z : Matrix X X K) :
      Z ∈ Space (entries V) ↔ readPair (Pieces.normalized V n) Z = Z := by
    refine ⟨fun hz => by rw [as_kernel]; exact restore g.pairing hz,fun hz => ?_⟩
    exact ((g.projected Z Z).mpr hz.symm).1
  exact SetLike.ext fun Z => (characterize Z).trans (he.symm ▸ (characterize' Z).symm)

omit [DecidableEq X] in
theorem center_coefficients (h : Pieces U m) {Z : Matrix X X K} (hz : Z ∈ Space (entries U))
    (comm : ∀ i a b, Commute (U i a b) Z) : ∃ s : I → K, Z = ∑ i, s i • block U i := by
  let p (i : I) := Classical.choice (inferInstance : Nonempty (A i))
  have off (i : I) (a b : A i) (he : a ≠ b) : Matrix.trace (U i b a * Z) = 0 := by
    calc
      Matrix.trace (U i b a * Z) = Matrix.trace ((U i b a * U i a a) * Z) := by rw [h.unit,ite_eq_left rfl]
      _ = Matrix.trace (U i b a * (Z * U i a a)) := by rw [Matrix.mul_assoc,(comm i a a).eq]
      _ = Matrix.trace ((U i a a * U i b a) * Z) := by
        rw [← Matrix.mul_assoc,Matrix.trace_mul_comm (U i b a * Z),Matrix.mul_assoc]
      _ = 0 := by rw [h.unit,ite_eq_right he,Matrix.zero_mul,Matrix.trace_zero]
  have diagonal (i : I) (a b : A i) : Matrix.trace (U i a a * Z) = Matrix.trace (U i b b * Z) := by
    calc
      Matrix.trace (U i a a * Z) = Matrix.trace ((U i a b * U i b a) * Z) := by rw [h.unit,ite_eq_left rfl]
      _ = Matrix.trace ((U i b a * Z) * U i a b) := by rw [Matrix.mul_assoc,Matrix.trace_mul_comm]
      _ = Matrix.trace (U i b b * Z) := by rw [Matrix.mul_assoc,← (comm i a b).eq,← Matrix.mul_assoc,h.unit,ite_eq_left rfl]
  refine ⟨fun i => (m i : K)⁻¹ * Matrix.trace (U i (p i) (p i) * Z),?_⟩
  calc
    Z = readPair (kernel (entries U) (mates U m)) Z := (restore h.pairing hz).symm
    _ = _ := by
      rw [assembled,Fintype.sum_sigma]
      simp only [Fintype.sum_prod_type,entries,mates,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,
        block,Finset.smul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun a _ => ?_))
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
      · rw [diagonal i a (p i)]
      · intro b _ he
        rw [off i a b he.symm,mul_zero,zero_smul]

omit [DecidableEq X] in
private theorem block_times_center (h : Pieces U m) {Z : Matrix X X K} (hz : Z ∈ Space (entries U))
    (comm : ∀ i a b, Commute (U i a b) Z) (i : I) : ∃ c : K, block U i * Z = c • block U i := by
  obtain ⟨c,hc⟩ := h.center_coefficients hz comm
  refine ⟨c i,?_⟩
  rw [hc,Matrix.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),Matrix.mul_smul,h.block_resolution.idem]
  intro j _ ne
  rw [Matrix.mul_smul,h.block_resolution.orth _ _ ne.symm,smul_zero]

omit [DecidableEq X] in
private theorem absorb_idempotent {P Q : Matrix X X K} (qq : Q * Q = Q) {c : K}
    (eq : P * Q = c • P) (live : P * Q ≠ 0) : P * Q = P := by
  have hc : c ≠ 0 := fun h => live (by simp [eq,h])
  have h := congrArg (· * Q) eq
  rw [Matrix.mul_assoc,qq,Matrix.smul_mul] at h
  exact smul_right_injective _ hc (h.symm.trans eq)

private theorem match_one_block (h : Pieces U m) (g : Pieces V n) (same : Space (entries U) = Space (entries V))
    (i : I) : ∃ j, block U i = block V j := by
  have mem : block U i ∈ Space (entries V) := same ▸ block_in_span i
  have live : ∃ j, block V j * block U i ≠ 0 := by
    by_contra! zero
    apply h.block_resolution.live i
    rw [← g.unit_sum_fixes mem,Matrix.sum_mul,Finset.sum_eq_zero (fun j _ => zero j)]
  obtain ⟨j,hj⟩ := live
  have mem' : block V j ∈ Space (entries U) := same.symm ▸ block_in_span j
  have comm : Commute (block U i) (block V j) := h.block_commutes i mem'
  obtain ⟨a,ha⟩ := g.block_times_center mem (fun k c b =>
    (h.block_commutes i (same.symm ▸ marked (P := entries V) ⟨k,c,b⟩)).symm) j
  obtain ⟨b,hb⟩ := h.block_times_center mem' (fun k c e =>
    (g.block_commutes j (same ▸ marked (P := entries U) ⟨k,c,e⟩)).symm) i
  have uv := absorb_idempotent (g.block_resolution.idem j) hb (comm.eq.symm ▸ hj)
  have vu := absorb_idempotent (h.block_resolution.idem i) ha hj
  exact ⟨j,uv.symm.trans (comm.eq.trans vu)⟩

/-- A numerical decomposition and a geometric one of the same trace
projector have exactly the same primitive block projectors. -/
theorem match_blocks (h : Pieces U m) (g : Pieces V n) (he : Pieces.normalized U m = Pieces.normalized V n) :
    ∃ e : I ≃ J, ∀ i, block U i = block V (e i) := by
  have same := h.same_space g he
  choose e hp using h.match_one_block g same
  refine ⟨Equiv.ofBijective e ⟨?_,?_⟩,hp⟩
  · intro i j hEq
    exact h.block_resolution.injective ((hp i).trans ((congrArg (block V) hEq).trans (hp j).symm))
  · intro j
    obtain ⟨i,hi⟩ := g.match_one_block h same.symm j
    exact ⟨i,g.block_resolution.injective ((hp i).symm.trans hi.symm)⟩

end Holant.Oracle.Chart.Pieces
