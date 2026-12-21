import Framework.Gram
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! One spanning list from an arbitrary family of actual diagrams. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Framework
open Module Matrix

theorem sample {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {α : Type*} (X : α → V) :
    ∃ n ≤ finrank ℂ V, ∃ a : Fin n → α, Function.Injective a ∧
      ∀ z ∈ Submodule.span ℂ (Set.range X), ∃ c : Fin n → ℂ, ∑ i, c i • X (a i) = z := by
  classical
  obtain ⟨κ,b,hb,hs,hi⟩ := exists_linearIndependent' ℂ X
  let _ := hi.finite
  let _ := Fintype.ofFinite κ
  let e := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ,hi.fintype_card_le_finrank,b ∘ e,hb.comp e.injective,?_⟩
  intro z hz
  rw [← hs,Submodule.mem_span_range_iff_exists_fun] at hz
  obtain ⟨c,rfl⟩ := hz
  exact ⟨c ∘ e,e.sum_comp (fun i => c i • X (b i))⟩

namespace Visible
variable {α : Type*} {ι κ : Type} [Fintype ι] [Fintype κ]
variable (X : α → Matrix ι ι ℂ) (Y : α → Matrix κ κ ℂ)

/-- Active cycle reconstruction. At full visible dimension the missing
trace of a binary word is determined by its insertions into branching cuts. -/
theorem cycle_reconstruction [DecidableEq ι] [DecidableEq κ]
    (h : SameData X Y) (ux : 1 ∈ space X) (uy : 1 ∈ space Y)
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (mb : ∀ b ∈ space Y, b*B ∈ space Y)
    (ins : ∀ i, trace (A*X i) = trace (B*Y i)) : trace A = trace B := by
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp ux
  change combine X c = 1 at hc
  have ex : Represents (space X) (combine X c) := ⟨combine_mem _ _,by simp [hc]⟩
  have ey : Represents (space Y) (combine Y c) := by
    apply (gram_iff Y c).mp
    intro j
    simp only [← h.two,← h.one]
    exact (gram_iff X c).mpr ex j
  have by' : B ∈ space Y := by simpa using mb _ uy
  have t : trace (A*combine X c) = trace (B*combine Y c) := by
    simp only [combine, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, ins]
  rwa [hc,mul_one,trace_mul_comm B,ey.pair _ by'] at t

/-- A single sample of at most d² genuine transfers handles all binary
word insertions. Its coefficients are independent of the word. -/
theorem cycle_sample [DecidableEq ι] (u : 1 ∈ space X) :
    ∃ n ≤ Fintype.card ι ^ 2, ∃ (a : Fin n → α) (c : Fin n → ℂ),
      ∀ A : Matrix ι ι ℂ, trace A = ∑ j, c j * trace (A * X (a j)) := by
  obtain ⟨n,hn,a,_,ha⟩ := sample X
  obtain ⟨c,hc⟩ := ha _ u
  refine ⟨n,by simpa [finrank_matrix,sq] using hn,a,c,fun A => ?_⟩
  have t := congrArg (fun M => trace (A*M)) hc
  simpa only [Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul,
    mul_one] using t.symm

end Visible
end Holant.Framework
