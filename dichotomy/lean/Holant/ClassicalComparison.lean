import Holant.ClassicalFlat

/-!
# Compatibility of independently recovered line systems

Test the translated overlap table. Every column line of the second system
then belongs to exactly one line of the first. Equal matrix dimensions
give a bijection of labels.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Channel Matrix ClassicalSum
open scoped MatrixOrder ComplexOrder

variable {X G H : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype G] [AddCommGroup G] [Fintype H] [AddCommGroup H]

namespace Projective

variable (T : Projective X G) (V : Projective X H)

theorem at_zero (A : Op X) : trace (T.U 0 * A) ≠ 0 ↔ trace A ≠ 0 := by
  obtain ⟨c,hc⟩ := T.zero_line
  have hn : c ≠ 0 := fun hz => T.nz 0 (by rw [hc,hz,zero_smul])
  rw [hc,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,smul_eq_mul,mul_ne_zero_iff,
    and_iff_right hn]

theorem overlap (t : H) : ∃ b, trace ((T.U b)ᴴ * V.U t) ≠ 0 := by
  by_contra! h
  have ht : trace ((V.U t)ᴴ * V.U t) = 0 := by
    obtain ⟨E,he⟩ := T.basis
    conv_lhs => arg 1; arg 1; rw [← E.sum_repr (V.U t)]
    simp only [Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,Matrix.sum_mul,
      Matrix.smul_mul,Matrix.trace_sum,Matrix.trace_smul,he,h,smul_zero,Finset.sum_const_zero]
  rw [V.unit,Matrix.trace_one] at ht
  exact Splitting.card_ne ht

def comparison (p : G × H) (a : G) :=
  Complex.normSq (trace (T.U a * ((T.U p.1)ᴴ * V.U p.2)))

theorem origin_row {a : G} : T.comparison V (0,0) a ≠ 0 ↔ a = 0 := by
  obtain ⟨c,hc⟩ := T.zero_line
  obtain ⟨d,hd⟩ := V.zero_line
  have hn : c ≠ 0 := fun hz => T.nz 0 (by rw [hc,hz,zero_smul])
  have hm : d ≠ 0 := fun hz => V.nz 0 (by rw [hd,hz,zero_smul])
  have he : trace (T.U a) ≠ 0 ↔ a = 0 := by
    constructor
    · exact fun h => Classical.byContradiction fun ha => h (T.off _ ha)
    · rintro rfl
      rw [hc,Matrix.trace_smul,smul_eq_mul,Matrix.trace_one]
      exact mul_ne_zero hn (Splitting.card_ne (X := X))
  change Complex.normSq (trace (T.U a * ((T.U 0)ᴴ * V.U 0))) ≠ 0 ↔ a = 0
  rw [show ∀ z : ℂ, Complex.normSq z ≠ 0 ↔ z ≠ 0 from fun _ => Complex.normSq_eq_zero.not,hc,hd,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
    Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul,mul_ne_zero_iff,mul_ne_zero_iff,
    and_iff_right (star_ne_zero.mpr hn),and_iff_right hm,he]

variable (h : Tested (T.comparison V))

include h in
theorem same_line (t : H) : ∃ (b : G) (c : ℂ), c ≠ 0 ∧ V.U t = c • T.U b := by
  obtain ⟨b,hb⟩ := T.overlap V t
  let A := (T.U b)ᴴ * V.U t
  let d := trace A
  have hd : d ≠ 0 := hb
  have hz : T.comparison V (b,t) 0 ≠ 0 :=
    Complex.normSq_eq_zero.not.mpr ((T.at_zero A).mpr hd)
  have hA : d⁻¹ • A = (Fintype.card X : ℂ)⁻¹ • (1 : Op X) := by
    apply T.scalar_of_vanishing
    · rw [Matrix.trace_smul,smul_eq_mul]
      exact inv_mul_cancel₀ hd
    · intro a ha
      have hn : T.comparison V (b,t) a = 0 := by
        by_contra h'
        exact ha ((T.origin_row V).mp (h.rectangle hz ((T.origin_row V).mpr rfl) h'))
      have he : trace (T.U a * A) = 0 := Complex.normSq_eq_zero.mp hn
      rw [Matrix.smul_mul,Matrix.trace_smul,Matrix.trace_mul_comm,he,smul_zero]
  have he : A = (d * (Fintype.card X : ℂ)⁻¹) • (1 : Op X) := by
    rw [← smul_smul,← hA,smul_inv_smul₀ hd]
  refine ⟨b,_,mul_ne_zero hd (inv_ne_zero (Splitting.card_ne (X := X))),?_⟩
  have hf := congrArg (fun B => T.U b * B) he
  unfold A at hf
  rwa [← Matrix.mul_assoc,mul_eq_one_comm.mp (T.unit b),Matrix.one_mul,
    Matrix.mul_smul,Matrix.mul_one] at hf

omit [Nonempty X] in
theorem labels {x y : G} {c : ℂ} (hc : c ≠ 0) (he : T.U x = c • T.U y) : x = y := by
  obtain ⟨E,hE⟩ := T.basis
  rw [← hE,← hE] at he
  by_contra h
  have hf := congrArg (fun A => E.repr A y) he
  simp [Module.Basis.repr_self,h] at hf
  exact hc hf.symm

include h in
theorem permute : ∃ e : H ≃ G, ∀ t, ∃ c : ℂ, c ≠ 0 ∧ V.U t = c • T.U (e t) := by
  choose b c hc he using T.same_line V h
  have hi : Function.Injective b := by
    intro s t hst
    apply V.labels (div_ne_zero (hc s) (hc t))
    rw [he,he,hst,smul_smul,div_mul_cancel₀ _ (hc t)]
  have hc' : Fintype.card H = Fintype.card G := V.cardinality.trans T.cardinality.symm
  have hb := (Fintype.bijective_iff_injective_and_card b).mpr ⟨hi,hc'⟩
  exact ⟨Equiv.ofBijective b hb,fun t => ⟨c t,hc t,he t⟩⟩

end Projective

end Holant.Pauli

