import Holant.ClassicalTurnConditional
import Holant.ClassicalLiftCheck

/-!
# Uniform one-position marginals and the pure/product alternative
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Pauli
namespace Change

open Matrix Channel Bundle Slot.Hilbert
open scoped MatrixOrder ComplexOrder Kronecker Classical

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] [∀ i, DecidableEq (D i)]
  {f : Config D → ℂ} {i j : I}

def FlatSlots (f : Config D → ℂ) : Prop :=
  ∀ i, ∃ a : ℂ, 0 < a ∧ reduced f (one D i) = a • 1

theorem FlatSlots.scaled (h : FlatSlots f) {c : ℂ} (hc : c ≠ 0) : FlatSlots (c • f) := by
  intro i
  obtain ⟨a,ha,e⟩ := h i
  exact ⟨_,mul_pos (Slot.Array.scaled hc) ha,by rw [reduced_scale,e,smul_smul]⟩

theorem FlatSlots.product (h : FlatSlots f) (g : Ready f)
    (e : i ∉ ({j} : Finset I)) (hn : ¬ g.Bond i j) :
    ∃ a : ℂ, 0 < a ∧ reduced f ((one D j).add i e) = a • 1 := by
  obtain ⟨b,hb,eb⟩ := h j
  by_cases hd : 1 < g.ranks.dim i
  · obtain ⟨a,ha,ea⟩ := h i
    have ne : j ≠ i := (show i ≠ j from fun h => e (by rw [h]; simp)).symm
    have hi := (g.ranks.pair hd ne).resolve_right fun v => hn ⟨hd,ne,v.2⟩
    exact ⟨_,mul_pos ha hb,by rw [g.product _ e hd hi,ea,eb,Matrix.smul_kronecker,
      Matrix.kronecker_smul,Matrix.one_kronecker_one,smul_smul]⟩
  have hl : Fintype.card (D i) ≤ 1 := le_of_not_gt hd
  let _ : Subsingleton (D i) := Fintype.card_le_one_iff_subsingleton.mp hl
  let _ : Unique (D i) := uniqueOfSubsingleton (Classical.arbitrary _)
  have hp := rest (f := f) (one D j) (j := i) e
  rw [eb] at hp
  refine ⟨b,hb,?_⟩
  ext ⟨x,y⟩ ⟨a,z⟩
  have eq := congrArg (fun M => M y z) hp
  simp only [right,Matrix.of_apply,Fintype.sum_unique] at eq
  rw [Subsingleton.elim x default,Subsingleton.elim a default,eq]
  simp [Matrix.one_apply]

theorem FlatSlots.factor (h : FlatSlots f) (g : Ready f)
    (b : g.Bond i j) (Q : Paired f i j) : Slot.Toral.Proportional Q.W := by
  obtain ⟨x,hx,ex⟩ := h i
  obtain ⟨y,hy,ey⟩ := h j
  have et : trace (x • (1 : Op (D i))) = trace (y • (1 : Op (D j))) := by
    rw [← ex,← ey,reduced_trace _ _ g.normalized,reduced_trace _ _ g.normalized]
  have e : Fintype.card (D j) = Fintype.card (D i) := b.same
  have hn : (Fintype.card (D i) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_one,Matrix.trace_one,e,smul_eq_mul,
    smul_eq_mul] at et
  have hxy : x = y := mul_right_cancel₀ hn et
  subst y
  refine ⟨Q.weight⁻¹ * x,mul_pos (inv_pos.mpr Q.positive) hx,?_,?_⟩
  · rw [mul_smul,← ex,Q.first_image,inv_smul_smul₀ Q.positive.ne']
  apply Matrix.transpose_injective
  rw [Matrix.transpose_smul,Matrix.transpose_one,mul_smul,← ey,Q.second_image,
    inv_smul_smul₀ Q.positive.ne']

omit [∀ i, DecidableEq (D i)] in
theorem ready_live (g : Ready f) : f ≠ 0 := by
  intro he
  have h := g.normalized
  rw [he] at h
  simp [NormOne] at h

end Change

end Holant.Pauli

