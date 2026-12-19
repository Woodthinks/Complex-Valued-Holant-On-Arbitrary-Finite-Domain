import Holant.ResidueCenterExtension
import Holant.ResidueMatrixFrame

/-! The bounded arithmetic search can use ordinary finite catalogues:
the trace-dual matrix units occupy at most the ambient matrix dimension,
and each multiplicity can be read as an idempotent rank. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Pieces
open Matrix
open scoped Classical

variable {I X K : Type} [Fintype I] [Fintype X] [DecidableEq X] [Field K]
  {B : I → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  {U : ∀ i, B i → B i → Matrix X X K} {m : I → ℕ}

theorem tag_bound (h : Pieces U m) : Fintype.card (Tag B) ≤ Fintype.card X ^ 2 := by
  have hi : LinearIndependent K (entries U) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have ht := congrArg (fun A : Matrix X X K => (mates U m i * A).trace) hc
    simp only [Matrix.mul_sum,Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul,h.pairing,Matrix.trace_zero,mul_ite,mul_one,mul_zero] at ht
    simpa only [Finset.sum_ite_eq,Finset.mem_univ,ite_true] using ht
  simpa only [Module.finrank_matrix,Module.finrank_self,mul_one,pow_two] using hi.fintype_card_le_finrank

theorem factor_bounds [∀ i, Nonempty (B i)] (h : Pieces U m) :
    Fintype.card I ≤ Fintype.card X ^ 2 ∧ ∀ i, Fintype.card (B i) ≤ Fintype.card X ^ 2 := by
  let b (i : I) : B i := Classical.choice inferInstance
  constructor
  · have inj : Function.Injective (fun i => (⟨i,b i,b i⟩ : Tag B)) :=
      fun _ _ h => congrArg Sigma.fst h
    exact (Fintype.card_le_of_injective _ inj).trans h.tag_bound
  · intro i
    have inj : Function.Injective (fun a => (⟨i,a,b i⟩ : Tag B)) := by
      intro a c h
      exact congrArg Prod.fst (Sigma.mk.inj_iff.mp h).2.eq
    exact (Fintype.card_le_of_injective _ inj).trans h.tag_bound

theorem bounded_multiplicity [∀ i, Nonempty (B i)] (h : Pieces U m) :
    ∃ r : I → ℕ, (∀ i, r i ≤ Fintype.card X) ∧
      Pieces U r ∧ normalized U r = normalized U m := by
  let b (i : I) : B i := Classical.choice inferInstance
  let r (i : I) := (U i (b i) (b i)).rank
  have hr (i : I) : (r i : K) = (m i : K) := by
    rw [← idempotent_trace _ ((h.unit i _ _ _ _).trans (ite_eq_left rfl)), h.trace, ite_eq_left rfl]
  refine ⟨r,fun i => Matrix.rank_le_card_width _,⟨h.unit,h.cross,?_,?_⟩,?_⟩
  · intro i a c
    rw [hr,h.trace]
  · intro i
    rw [hr]
    exact h.good i
  · unfold normalized
    simp only [hr]

end Holant.Oracle.Chart.Pieces

namespace Holant.Oracle.Chart.Pieces
open Matrix
open scoped Classical

variable {I X K : Type} [Fintype I] [Fintype X] [DecidableEq X] [Field K]
  {B : I → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  {U : ∀ i, B i → B i → Matrix X X K} {m : I → ℕ}

omit [Fintype I] in
theorem tensor_frame_of_multiplicity {p : ℕ} [CharP K p] (hp : Fintype.card X < p)
    (h : Pieces U m) (i : I) (a : B i) (hm : m i ≤ Fintype.card X) :
    ∃ (A : Matrix X (B i × Fin (m i)) K) (C : Matrix (B i × Fin (m i)) X K),
      Frame (block U i) (fun t : B i × B i => U i t.1 t.2) A C
        (fun t => Matrix.single t.1 t.2 1) := by
  have hc : ((U i a a).rank : K) = (m i : K) := by
    rw [← idempotent_trace _ ((h.unit i _ _ _ _).trans (ite_eq_left rfl)), h.trace, ite_eq_left rfl]
  have he := (CharP.cast_eq_iff_mod_eq K p).mp hc
  rw [Nat.mod_eq_of_lt ((Matrix.rank_le_card_width (U i a a)).trans_lt hp),
    Nat.mod_eq_of_lt (hm.trans_lt hp)] at he
  exact he ▸ h.tensor_frame i a

end Holant.Oracle.Chart.Pieces
