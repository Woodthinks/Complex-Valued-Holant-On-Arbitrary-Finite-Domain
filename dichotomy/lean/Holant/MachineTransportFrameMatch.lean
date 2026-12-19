import Holant.MachineTransportMatch

/-! Coordinate changes between recovered frames respect the two tensor
factors on each corresponding primitive block. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Oracle.Chart.Pieces
open Matrix
open scoped Classical

variable {I J X K : Type} [Fintype I] [Fintype J] [Fintype X] [Field K]
  {A : I → Type} {B : J → Type} [∀ i, Fintype (A i)] [∀ j, Fintype (B j)]
  [∀ i, DecidableEq (A i)] [∀ j, DecidableEq (B j)]
  {U : ∀ i, A i → A i → Matrix X X K} {V : ∀ j, B j → B j → Matrix X X K} {m : I → ℕ} {n : J → ℕ}

def blockSpace (U : ∀ i, A i → A i → Matrix X X K) (i : I) :=
  Space (fun a : A i × A i => U i a.1 a.2)

omit [Fintype I] in
theorem into_component (h : Pieces U m) (i : I) {Z : Matrix X X K} (hz : Z ∈ Space (entries U)) :
    block U i * Z ∈ blockSpace U i := by
  unfold Space at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨j,a,b⟩,rfl⟩ := hz
    change block U i * U j a b ∈ _
    rw [h.block_mul_unit i j a b]
    by_cases he : i = j
    · subst j; rw [ite_eq_left rfl]; exact marked (P := fun a : A i × A i => U i a.1 a.2) (a,b)
    · rw [ite_eq_right he]; exact Submodule.zero_mem _
  | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [Matrix.mul_add]; exact Submodule.add_mem _ ha hb
  | smul z a _ ha => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ z ha

omit [Fintype I] [Fintype J] in
theorem component_eq (h : Pieces U m) (g : Pieces V n) (same : Space (entries U) = Space (entries V))
    {i : I} {j : J} (aligned : block U i = block V j) : blockSpace U i = blockSpace V j := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,b⟩,rfl⟩
    have z := g.into_component j (same ▸ marked (P := entries U) ⟨i,a,b⟩)
    change Pieces.block V j * U i a b ∈ _ at z
    rw [← aligned,h.block_mul_unit i i a b,ite_eq_left rfl] at z
    exact z
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,b⟩,rfl⟩
    have z := h.into_component i (same.symm ▸ marked (P := entries V) ⟨j,a,b⟩)
    change Pieces.block U i * V j a b ∈ _ at z
    rw [aligned,g.block_mul_unit j j a b,ite_eq_left rfl] at z
    exact z

theorem component_dimension (h : Pieces U m) (i : I) :
    Module.finrank K (blockSpace U i) = Fintype.card (A i) ^ 2 := by
  have hi : LinearIndependent K (entries U) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc t
    have ht := congrArg (fun A : Matrix X X K => (mates U m t * A).trace) hc
    simp only [Matrix.mul_sum,Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul,h.pairing,Matrix.trace_zero,mul_ite,mul_one,mul_zero] at ht
    simpa only [Finset.sum_ite_eq,Finset.mem_univ,ite_true] using ht
  have hsub : LinearIndependent K (fun a : A i × A i => U i a.1 a.2) :=
    hi.comp (Sigma.mk i) (fun _ _ eq => (Sigma.mk.inj_iff.mp eq).2.eq)
  calc
    Module.finrank K (blockSpace U i) = Fintype.card (A i × A i) := finrank_span_eq_card hsub
    _ = Fintype.card (A i) ^ 2 := by rw [Fintype.card_prod,pow_two]

theorem component_axis_card (h : Pieces U m) (g : Pieces V n) (same : Space (entries U) = Space (entries V))
    {i : I} {j : J} (aligned : block U i = block V j) : Fintype.card (A i) = Fintype.card (B j) := by
  apply Nat.pow_left_injective (n := 2) (by decide)
  change Fintype.card (A i) ^ 2 = Fintype.card (B j) ^ 2
  rw [← h.component_dimension i,← g.component_dimension j,h.component_eq g same aligned]

theorem match_blocks_and_axes [DecidableEq X] [∀ i, Nonempty (A i)] [∀ j, Nonempty (B j)]
    (h : Pieces U m) (g : Pieces V n) (he : Pieces.normalized U m = Pieces.normalized V n) :
    ∃ e : I ≃ J, (∀ i, Pieces.block U i = Pieces.block V (e i)) ∧ (∀ i, Nonempty (A i ≃ B (e i))) := by
  obtain ⟨e,hb⟩ := h.match_blocks g he
  exact ⟨e,hb,fun i => ⟨Fintype.equivOfCardEq (h.component_axis_card g (h.same_space g he) (hb i))⟩⟩

end Holant.Oracle.Chart.Pieces

namespace Holant.Oracle.Chart.Frame
open Matrix Pieces
open scoped Classical Kronecker

variable {I J X K : Type} [Fintype I] [Fintype J] [Fintype X] [Field K]
  {A : I → Type} {B : J → Type} [∀ i, Fintype (A i)] [∀ j, Fintype (B j)]
  [∀ i, DecidableEq (A i)] [∀ j, DecidableEq (B j)]
  {U : ∀ i, A i → A i → Matrix X X K} {V : ∀ j, B j → B j → Matrix X X K} {m : I → ℕ} {n : J → ℕ}
  {D E : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
  [Nonempty D] [Nonempty E]
  {U₀ U₁ : Matrix X (D × E) K} {V₀ V₁ : Matrix (D × E) X K}
  {i : I} {j : J} {F₀ : A i × A i → Matrix D D K} {F₁ : B j × B j → Matrix D D K}

omit [Fintype I] [Fintype J] in
/-- After labelling the same primitive block and reindexing its axes, any
two computed frames of that block differ by a product change of basis. -/
theorem factor_matching_block (h : Pieces U m) (g : Pieces V n)
    (same : Space (entries U) = Space (entries V)) (aligned : Pieces.block U i = Pieces.block V j)
    (first : Frame (Pieces.block U i) (fun t => U i t.1 t.2) U₀ V₀ F₀)
    (second : Frame (Pieces.block V j) (fun t => V j t.1 t.2) U₁ V₁ F₁) (full : Full F₀) :
    Nonempty (Product (V₀ * U₁) (V₁ * U₀)) := by
  have transfer {Z : Matrix X X K} (span : Z ∈ blockSpace V j) :
      ∃ M : Matrix D D K, V₁ * Z * U₁ = M ⊗ₖ (1 : Matrix E E K) := by
    unfold blockSpace Space at span
    induction span using Submodule.span_induction with
    | mem Z hZ => obtain ⟨t,rfl⟩ := hZ; exact ⟨F₁ t,second.slice t⟩
    | zero => exact ⟨0,by simp⟩
    | add Z W _ _ hZ hW =>
      obtain ⟨M,hM⟩ := hZ
      obtain ⟨L,hL⟩ := hW
      exact ⟨M+L,by rw [Matrix.mul_add,Matrix.add_mul,hM,hL,Matrix.add_kronecker]⟩
    | smul a Z _ hZ =>
      obtain ⟨M,hM⟩ := hZ
      exact ⟨a • M,by rw [Matrix.mul_smul,Matrix.smul_mul,hM,Matrix.smul_kronecker]⟩
  have obs (t : A i × A i) : U i t.1 t.2 ∈ blockSpace V j :=
    (h.component_eq g same aligned) ▸ marked (P := fun a : A i × A i => U i a.1 a.2) t
  choose M hM using fun t => transfer (obs t)
  exact Frame.unique first ⟨second.project.trans aligned.symm,second.inverse,hM⟩ full

end Holant.Oracle.Chart.Frame
