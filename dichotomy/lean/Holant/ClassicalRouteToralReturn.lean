import Holant.SixPeriod
import Holant.TorusFrame
import Holant.EmpiricalPhase

/-! A unitary physical return which centralizes the selected Hermitian
torus has a bounded power in that very torus. The auxiliary simultaneous
diagonalization only computes its logarithmic direction, which is then
expressed in the preselected weights. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Channel

open Matrix Gauge Mixing Corners
open scoped Classical ComplexStarModule

variable {X ι : Type} [Fintype X] [DecidableEq X]

theorem angleGate_eq {Q U : Rot X} {a b : X → ℝ} (h : realRotate Q a = realRotate U b) :
    angleGate Q a = angleGate U b := by
  have e : rotateDiagonal Q (Complex.ofReal ∘ a) * (1 : Op X) =
      (1 : Op X) * rotateDiagonal U (Complex.ofReal ∘ b) := by
    rw [Matrix.mul_one,Matrix.one_mul]
    exact h
  have g := rotated_intertwine Q U (Complex.ofReal ∘ a) (Complex.ofReal ∘ b)
    (fun x => Complex.exp (x * Complex.I)) e
  simpa only [Matrix.mul_one,Matrix.one_mul,angleGate,angleUnit,Function.comp_def] using g

theorem joint_unitary (T : ι → Op X) (hT : ∀ i, (T i).IsHermitian)
    (hcomm : ∀ i j, Commute (T i) (T j)) (M : Rot X) (hM : ∀ i, Commute M.val (T i)) :
    ∃ (Q : Rot X) (a : X → ℂ) (b : ι → X → ℝ),
      rotateDiagonal Q a = M.val ∧ (∀ x, star (a x) * a x = 1) ∧
      ∀ i, realRotate Q (b i) = T i := by
  let h (b : Bool) : selfAdjoint (Op X) := if b then imaginaryPart M.val else realPart M.val
  let S : Bool ⊕ ι → Op X := Sum.elim (fun b => (h b).val) T
  have hn : IsStarNormal M.val := (mem_unitary_iff_isStarNormal_and_realPart_sq_add_imaginaryPart_sq_eq_one.mp
    M.property).1
  have reim : Commute (realPart M.val : Op X) (imaginaryPart M.val : Op X) :=
    isStarNormal_iff_commute_realPart_imaginaryPart.mp hn
  have hparts (b : Bool) (i : ι) : Commute (h b).val (T i) := by
    have hs : Commute (star M.val) (T i) :=
      commute_star_comm.mpr (by rw [Matrix.star_eq_conjTranspose,(hT i).eq]; exact hM i)
    cases b
    · change Commute (realPart M.val : Op X) (T i)
      rw [realPart_apply_coe]
      exact ((hM i).add_left hs).smul_left _
    change Commute (imaginaryPart M.val : Op X) (T i)
    rw [imaginaryPart_apply_coe]
    exact (((hM i).sub_left hs).smul_left (2 : ℝ)⁻¹).smul_left (-Complex.I)
  obtain ⟨Q,p,hp⟩ := joint S
    (fun i => match i with | .inl b => (h b).property | .inr i => hT i) (by
      rintro (a|i) (b|j)
      · cases a <;> cases b
        · exact Commute.refl _
        · exact reim
        · exact reim.symm
        · exact Commute.refl _
      · exact hparts a j
      · exact (hparts b i).symm
      · exact hcomm i j)
  let a : X → ℂ := (Complex.ofReal ∘ p (.inl false)) +
    Complex.I • (Complex.ofReal ∘ p (.inl true))
  have h₁ : rotateDiagonal Q a = M.val := by
    have add (v w : X → ℂ) : rotateDiagonal Q (v + w) =
        rotateDiagonal Q v + rotateDiagonal Q w := by
      unfold rotateDiagonal
      rw [← map_add,Matrix.diagonal_add]
      rfl
    dsimp only [a]
    rw [add,rotateDiagonal_smul]
    change realRotate Q (p (.inl false)) + Complex.I • realRotate Q (p (.inl true)) = _
    rw [hp,hp]
    exact realPart_add_I_smul_imaginaryPart M.val
  have eq : star a * a = 1 := by
    apply rotateDiagonal_injective Q
    rw [← rotateDiagonal_mul,← rotateDiagonal_star,h₁,rotateDiagonal_one,rot_left]
  exact ⟨Q,a,fun i => p (.inr i),h₁,congrFun eq,fun i => hp (.inr i)⟩

end Holant.Channel

namespace Holant.Pauli.Change.Choice

open Matrix Holant.Channel Gauge Mixing
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]
  {K : I → Type} [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
  {R : ∀ i, Set (Op (K i))} {g : Config K → ℂ}
  (L : Choice R g) (i : I) {Q : Rot (K i)} (hQ : L.Reads i Q)

include hQ in
theorem centralizing_period {m : ℕ} (hR : Six.Admits (R i)) (hb : Six.Bound (K i) m)
    (M : Rot (K i)) (hm : M.val ∈ R i)
    (hc : ∀ T ∈ L.torus i, Commute M.val T) :
    ∃ z ∈ toral (R i) Q, M.val ^ m = angleGate Q z := by
  let T : L.torus i → Op (K i) := Subtype.val
  obtain ⟨B,a,b,ha,hu,he⟩ := joint_unitary T
    (fun t => (L.within i t.property).2.1) (fun s t => L.commute i s.property t.property)
    M (fun t => hc _ t.property)
  obtain ⟨y,hy,hm⟩ := hR.period hb (ha.symm ▸ hm) hu
  have ht : realRotate B y ∈ L.torus i := by
    apply L.maximal i hy (realRotate_hermitian B y)
    intro U hU
    have eq : realRotate B (b ⟨U,hU⟩) = U := he ⟨U,hU⟩
    exact eq ▸ diagonal_commute B y (b ⟨U,hU⟩)
  obtain ⟨z,hz,hz'⟩ := hQ.expand ht
  exact ⟨z,hz,by rw [← ha,hm,angleGate_eq hz'.symm]⟩

end Holant.Pauli.Change.Choice
