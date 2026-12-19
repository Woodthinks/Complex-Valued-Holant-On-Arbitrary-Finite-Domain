import Holant.Marginal
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Module.Submodule.Ker

/-! Linearization of the three-bundle identity, Section 7. The six slots are
in ket, ket, ket, bra, bra, bra order. Both contractions are linear in this
one array. Taking a span is justified only after synchronization. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Delta
open Marginal

abbrev Mixed (U : Type) := U → U → U → U → U → U → ℂ

variable {X Y Z : Type}

def flatten (t : Tensor X Y Z) (u : X × Y × Z) := t u.1 u.2.1 u.2.2

def mixed (t : Tensor X Y Z) : Mixed (X × Y × Z) :=
  fun a b c u v w => (flatten t a * star (flatten t u)) *
    (flatten t b * star (flatten t v)) * (flatten t c * star (flatten t w))

variable [Fintype X] [Fintype Y] [Fintype Z]
variable (y : Y) (z : Z) (v : Y) (w : Z)

def left (M : Mixed (X × Y × Z)) : ℂ :=
  ∑ i, ∑ j, ∑ a : Z × X, ∑ b : X, ∑ c : Y × X,
    M (a.2,y,a.1) (b,i,z) (c.2,c.1,j) (a.2,i,a.1) (b,v,j) (c.2,c.1,w)

def right (M : Mixed (X × Y × Z)) : ℂ :=
  ∑ i, ∑ j, ∑ a : Y × X, ∑ b : X, ∑ c : Z × X,
    M (a.2,a.1,z) (b,y,j) (c.2,i,c.1) (a.2,a.1,j) (b,i,w) (c.2,v,c.1)

def entry : Mixed (X × Y × Z) →ₗ[ℂ] ℂ where
  toFun M := left y z v w M - right y z v w M
  map_add' := by
    intro A B
    simp only [left, right, Pi.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' := by
    intro a M
    simp only [left, right, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      mul_sub, Finset.mul_sum]

private theorem distribute {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (a : A → ℂ) (b : B → ℂ) (c : C → ℂ) :
    (∑ i, a i) * (∑ j, b j) * (∑ k, c k) = ∑ i, ∑ j, ∑ k, a i * b j * c k := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

theorem left_eval (t : Tensor X Y Z) :
    left y z v w (mixed t) = lhs t y z v w := by
  unfold left lhs
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  have e := distribute (fun a : Z × X => t a.2 y a.1 * star (t a.2 i a.1))
    (fun b => t b i z * star (t b v j)) (fun c : Y × X => t c.2 c.1 j * star (t c.2 c.1 w))
  simpa only [first, second, joint, Fintype.sum_prod_type, mixed, flatten] using e.symm

theorem right_eval (t : Tensor X Y Z) :
    right y z v w (mixed t) = rhs t y z v w := by
  unfold right rhs
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  have e := distribute (fun a : Y × X => t a.2 a.1 z * star (t a.2 a.1 j))
    (fun b => t b y j * star (t b i w)) (fun c : Z × X => t c.2 i c.1 * star (t c.2 v c.1))
  simpa only [first, second, joint, Fintype.sum_prod_type, mixed, flatten] using e.symm

theorem entry_eval (t : Tensor X Y Z) :
    entry y z v w (mixed t) = lhs t y z v w - rhs t y z v w := by
  change left y z v w _ - right y z v w _ = _
  rw [left_eval, right_eval]

theorem span_test (S : Set (Tensor X Y Z)) :
    (∀ t ∈ S, Pass t) ↔ ∀ y z v w, Submodule.span ℂ (mixed '' S) ≤
      LinearMap.ker (entry (X := X) y z v w) := by
  constructor
  · intro h i j k l
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    exact LinearMap.mem_ker.mpr ((entry_eval _ _ _ _ t).trans
      (sub_eq_zero.mpr (h t ht i j k l)))
  · intro h t ht i j k l
    have he := LinearMap.mem_ker.mp (h i j k l (Submodule.subset_span ⟨t,ht,rfl⟩))
    rw [entry_eval] at he
    exact sub_eq_zero.mp he

end Holant.Delta
