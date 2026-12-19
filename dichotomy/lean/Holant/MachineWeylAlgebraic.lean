import Holant.MachineWeylChoice
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Weyl coordinates for an algebraic line register can be chosen over
the field of algebraic complex numbers. The existence uses the actual
polynomial chart system, including both inverse equations. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Chart.Weyl

open Matrix Quadratic
open scoped Classical

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I]

structure AlgebraicChart (d : ℕ) (Q : I → Matrix (D × D) (D × D) ℂ) where
  G : Type
  B : Type
  [finiteG : Fintype G]
  [eqG : DecidableEq G]
  [groupG : AddCommGroup G]
  [finiteB : Fintype B]
  [groupB : AddCommGroup B]
  sizeG : Fintype.card G ≤ d
  sizeB : Fintype.card B ≤ d
  U : Matrix D G ℂ
  V : Matrix G D ℂ
  P : Characters G B ℂ
  coord : Coordinates Q U V P
  entry : ∀ i, IsAlgebraic ℚ (pack U V P.val i)

attribute [instance] AlgebraicChart.finiteG AlgebraicChart.eqG AlgebraicChart.groupG
  AlgebraicChart.finiteB AlgebraicChart.groupB

theorem algebraic_chart {d : ℕ} {Q : I → Matrix (D × D) (D × D) ℂ}
    (hQ : ∀ i x y, IsAlgebraic ℚ (Q i x y)) (h : Applicable d Q) : Nonempty (AlgebraicChart d Q) := by
  obtain ⟨G,B,_,_,_,_,_,hg,hb,U,V,P,coord⟩ := h
  let K := algebraicClosure ℚ ℂ
  let _ : IsAlgClosed K := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  let q (p : Given D I) : K := ⟨data Q p,mem_algebraicClosure_iff.mpr (hQ p.1 p.2.1 p.2.2)⟩
  have hq : (algebraMap K ℂ) ∘ q = data Q := rfl
  obtain ⟨x,hx⟩ := (equations D I G B).specialize q (pack U V P.val) (by rw [hq]; exact witness coord)
  let y : Entry D G B → ℂ := (algebraMap K ℂ) ∘ x
  have hy := (equations D I G B).change (algebraMap K ℂ) hx
  rw [hq] at hy
  have hNonzero : Nonempty B := ⟨0⟩
  have hcard : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  obtain ⟨P',hP',hcoord⟩ := obtain_chart (Q := Q) (w := y) hcard hy
  refine ⟨{
    G := G
    B := B
    sizeG := hg
    sizeB := hb
    U := left y
    V := right y
    P := P'
    coord := hcoord
    entry := ?_ }⟩
  intro i
  rw [hP']
  have e : pack (left y) (right y) (table y) i = y i := by cases i with
    | inl a => cases a; rfl
    | inr a => cases a with
      | inl b => cases b; rfl
      | inr b => cases b; rfl
  rw [e]
  exact mem_algebraicClosure_iff.mp (x i).property

omit [Fintype I] in
theorem AlgebraicChart.U_algebraic {d : ℕ} {Q : I → Matrix (D × D) (D × D) ℂ}
    (A : AlgebraicChart d Q) (i : D) (j : A.G) : IsAlgebraic ℚ (A.U i j) := A.entry (.inl (i,j))

omit [Fintype I] in
theorem AlgebraicChart.V_algebraic {d : ℕ} {Q : I → Matrix (D × D) (D × D) ℂ}
    (A : AlgebraicChart d Q) (i : A.G) (j : D) : IsAlgebraic ℚ (A.V i j) := A.entry (.inr (.inl (i,j)))

end Holant.Oracle.Chart.Weyl
