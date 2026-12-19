import Holant.MachineTraceFamily

/-!
# Matrix units with spectator multiplicity

A system of matrix units has the trace-dual family obtained by
swapping the indices and dividing by the spectator multiplicity.
Consequently the trace projector, in two-wire form, is the sum of
the partial exchanges weighted by reciprocal multiplicity.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart
open Matrix
open scoped Kronecker
variable {I X k : Type} [Fintype I] [Fintype X] [Field k]
  {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

structure Pieces (D : ∀ i, A i → A i → Matrix X X k) (m : I → ℕ) : Prop where
  unit : ∀ i (a b c d : A i), D i a b * D i c d = if b = c then D i a d else 0
  cross : ∀ i j, i ≠ j → ∀ (a b : A i) (c d : A j), D i a b * D j c d = 0
  trace : ∀ i (a b : A i), Matrix.trace (D i a b) = if a = b then (m i : k) else 0
  good : ∀ i, (m i : k) ≠ 0

namespace Pieces
abbrev Tag (A : I → Type) := Σ i, A i × A i

variable (D : ∀ i, A i → A i → Matrix X X k) (m : I → ℕ)
def entries (t : Tag A) := D t.1 t.2.1 t.2.2
def mates (t : Tag A) := (m t.1 : k)⁻¹ • D t.1 t.2.2 t.2.1
def block (i : I) := ∑ a, D i a a
def part (i : I) := ∑ a, ∑ b, D i a b ⊗ₖ D i b a
def swap := ∑ i, part D i
def equal := ∑ i, block D i ⊗ₖ block D i
def normalized := ∑ i, (m i : k)⁻¹ • part D i

omit [∀ i, DecidableEq (A i)] [Fintype X] in
theorem as_kernel : normalized D m = kernel (entries D) (mates D m) := by
  rw [normalized,kernel,Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type,entries,mates,part,Finset.smul_sum,kronecker_smul]

variable {m D} (h : Pieces D m)
include h

omit [Fintype I] [∀ i, Fintype (A i)] in
theorem both : Space (entries D) = Space (mates D m) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,a,b⟩,rfl⟩
    have e := (Space (mates D m)).smul_mem (m i : k)
      (marked (P := mates D m) ⟨i,b,a⟩)
    change D i a b ∈ Space (mates D m)
    simpa only [mates,smul_smul,mul_inv_cancel₀ (h.good i),one_smul] using e
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,a,b⟩,rfl⟩
    exact Submodule.smul_mem _ _ (marked (P := entries D) ⟨i,b,a⟩)

omit [Fintype I] [∀ i, Fintype (A i)] in
theorem pairing [DecidableEq I] (i j : Tag A) :
    Matrix.trace (mates D m i * entries D j) = if i = j then 1 else 0 := by
  rcases i with ⟨i,a,b⟩
  rcases j with ⟨j,c,d⟩
  simp only [mates,entries,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  by_cases e : i = j
  · subst j
    rw [h.unit]
    by_cases f : a = c
    · subst c
      simp [h.trace,h.good]
    · simp [f]
  rw [h.cross _ _ e,Matrix.trace_zero,mul_zero,ite_eq_right
    (fun t => e (Sigma.mk.inj t).1)]

theorem projected : Projection (fun U => U ∈ Space (entries D)) (normalized D m) := by
  classical
  rw [as_kernel]
  exact projection h.pairing h.both

end Pieces
end Holant.Oracle.Chart
