import Holant.CookWeights
import Holant.CookUnionProgram
import Holant.ChannelWeightedLabel
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Isolating a sector by a fixed list of tests

All distinguishing coefficients lie in the field of algebraic
numbers. They are fixed before the input diagram is supplied.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.TwoWire.Fibre
open Oracle Channel
open scoped Classical

variable {I : Type} {B : I → Type}
variable [Fintype I] [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
variable (V : ∀ l, Gate (B l)) (alg : ∀ l x y, IsAlgebraic ℚ (V l x y))

omit [Fintype I] in
include alg in
theorem gate_integral (G : TwoWire Bool) (l : I) :
    G.value (withId (V l)) ∈ algebraicClosure ℚ ℂ := by
  apply sum_mem
  intro x _
  apply prod_mem
  intro v _
  rw [withId]
  split
  · exact mem_algebraicClosure_iff.mpr (alg _ _ _)
  · rw [Matrix.one_apply]
    split
    · exact one_mem _
    · exact zero_mem _

variable [∀ l, Nonempty (B l)]

include alg in
theorem distinguish (l : I) :
    ∃ (A : Type) (_ : Fintype A) (w : A → List (TwoWire Bool)) (k : A → ℂ),
      (∀ a, IsAlgebraic ℚ (k a)) ∧
      ∀ G : TwoWire Bool, G.value (withId (V l)) = ∑ a, k a * weight V (G.tests (w a)) := by
  let K := algebraicClosure ℚ ℂ
  let f := K.val
  let v := fun (G : TwoWire Bool) i => (⟨G.value (withId (V i)),gate_integral V alg G i⟩ : K)
  obtain ⟨s,c,h⟩ := Common.fix_weighted_label v (fun i => Fintype.card (B i))
    (fun _ => Fintype.card_pos) l
  refine ⟨s,inferInstance,Subtype.val,fun a => f (c a.val),?_,?_⟩
  · intro a
    exact mem_algebraicClosure_iff.mp (c a.val).property
  intro G
  have eq := congrArg f (h G)
  simp only [map_sum,map_mul,map_natCast] at eq
  rw [← Finset.sum_attach] at eq
  refine eq.trans ?_
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  have u : f (Common.test v a.val t) =
      (a.val.map (fun H => H.value (withId (V t)))).prod := by
    rw [Common.test,map_list_prod,List.map_map]
    rfl
  rw [u,tests_value,mul_assoc]
  rfl

end Holant.Cook.TwoWire.Fibre
