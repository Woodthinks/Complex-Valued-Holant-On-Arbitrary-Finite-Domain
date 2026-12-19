import Holant.ClassicalSlotAxis

/-!
# Multiplicative minors for positive compressions

A rectangularity identity obtained from one exchange at every slot
forces full tensor factorization. A single positive scalar suffices,
including when the slot set is empty.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Positive

open Matrix Finset Holant.Pauli Holant.Cook.Directed
open Holant.Pauli.Conditional
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {E : J → Op X} {D : Op X}

variable {I : Type} [Fintype I] [DecidableEq I] {T : I → Type}
  [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]

open Slot Change
variable {A : Op (Config T)}

def cut (x t : Config T) (i : I) : Config T := Function.update x i (t i)

omit [Fintype I] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] in
theorem swap_cut (x t : Config T) (i : I) :
    swap T {i} (x,t) = (cut x t i, cut t x i) := by
  ext j <;> by_cases h : j = i
  · subst j
    simp [Slot.swap,cut]
  · simp [Slot.swap,cut,h]
  · subst j
    simp [Slot.swap,cut]
  · simp [Slot.swap,cut,h]

omit [Fintype I] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] in
theorem cut_left (x t : Config T) (i : I) : cut (cut x t i) t i = cut x t i := by
  simp [cut]

omit [Fintype I] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] in
theorem cut_right (x t : Config T) (i : I) : cut t (cut x t i) i = t := by
  simp [cut]

omit [Fintype I] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] in
theorem cut_left' (x t : Config T) (i : I) : cut (cut t x i) t i = t := by
  simp [cut]

omit [Fintype I] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] in
theorem cut_right' (x t : Config T) (i : I) : cut t (cut t x i) i = cut t x i := by
  simp [cut]

theorem minor {i : I} (h : ∃ B C : Op (Config T), A ⊗ₖ (1 : Op (Config T)) =
    flipGate (swap T {i}) * (B ⊗ₖ C) * flipGate (swap T {i})) (x y t : Config T) :
    A x y * A t t = A (cut x t i) (cut y t i) * A (cut t x i) (cut t y i) := by
  obtain ⟨B,C,h⟩ := h
  have e (u v : Config T) : A u v = B (cut u t i) (cut v t i) * C (cut t u i) (cut t v i) := by
    have z := congrArg (fun M : Op (Config T × Config T) => M (u,t) (v,t)) h
    simp only [mul_flip,flip_mul,Matrix.kroneckerMap_apply,Matrix.one_apply_eq,mul_one] at z
    change A u v = (B ⊗ₖ C) (swap T {i} (u,t)) (swap T {i} (v,t)) at z
    rw [swap_cut,swap_cut] at z
    exact z
  rw [e x y,e t t,e (cut x t i),e (cut t x i)]
  have htt : cut t t i = t := by simp [cut]
  simp only [cut_left,cut_right,cut_left',cut_right',htt]
  ring

def slotPart (A : Op (Config T)) (t : Config T) (i : I) : Op (T i) :=
  (A t t)⁻¹ • A.submatrix (Function.update t i) (Function.update t i)

omit [Fintype I] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] in
theorem slotPart_pos (ha : A.PosDef) (t : Config T) (i : I) :
    (slotPart A t i).PosDef := by
  have hi : Function.Injective (Function.update t i) := by
    intro x y h
    simpa using congrFun h i
  exact (ha.submatrix hi).smul (inv_pos.mpr ha.diag_pos)

theorem slot_product (ha : A.PosDef)
    (h : ∀ i, ∃ B C : Op (Config T), A ⊗ₖ (1 : Op (Config T)) =
      flipGate (swap T {i}) * (B ⊗ₖ C) * flipGate (swap T {i})) (t : Config T) :
    A = A t t • Change.kron (slotPart A t) := by
  have ht : A t t ≠ 0 := ha.diag_pos.ne'
  have aux (s : Finset I) (x y : Config T)
      (hout : ∀ i, i ∉ s → x i = t i ∧ y i = t i) :
      A x y = A t t * ∏ i ∈ s, slotPart A t i (x i) (y i) := by
    induction s using Finset.induction_on generalizing x y with
    | empty =>
        have hx : x = t := funext fun i => (hout i (notMem_empty _)).1
        have hy : y = t := funext fun i => (hout i (notMem_empty _)).2
        rw [hx,hy,prod_empty,mul_one]
    | @insert i s hi ih =>
        have hxy (j : I) (hj : j ∉ s) : cut x t i j = t j ∧ cut y t i j = t j := by
          by_cases he : j = i
          · subst j
            simp [cut]
          · simpa only [cut,Function.update_of_ne he] using
              hout j (by simp [he,hj])
        have hh : A (cut x t i) (cut y t i) =
            A t t * ∏ j ∈ s, slotPart A t j (x j) (y j) := by
          rw [ih _ _ hxy]
          refine congrArg _ (Finset.prod_congr rfl ?_)
          intro j hj
          have he : j ≠ i := by rintro rfl; contradiction
          simp [cut,he]
        have hm := minor (h i) x y t
        rw [hh] at hm
        rw [prod_insert hi]
        change A x y = A t t * ((A t t)⁻¹ * A (cut t x i) (cut t y i) * _)
        apply mul_right_cancel₀ ht
        rw [hm]
        field_simp
  ext x y
  exact aux univ x y fun i hi => (hi (mem_univ i)).elim

end Positive
end Holant.Channel.Filtration