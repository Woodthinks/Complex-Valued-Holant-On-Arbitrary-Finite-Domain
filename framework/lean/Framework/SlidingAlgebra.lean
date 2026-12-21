import Framework.ReachCommutator

/-! Self-adjoint sliders form a linear space, closed under products of commuting elements. Full reachability produces a commutative unital subalgebra. -/
set_option autoImplicit false
set_option maxHeartbeats 1190000
noncomputable section
namespace Holant.Framework.Sliding
open Matrix Structure
variable {I D : Type} [Fintype D] [DecidableEq D] {r : I → ℕ}
variable (f : (i : I) → Tensor D (r i))

theorem unit : Centre f 1 := by
  refine ⟨transpose_one,?_⟩
  intro i _ j k
  exact (identity (f i) j).trans (identity (f i) k).symm

variable {f} {A B : Matrix D D ℂ}

theorem Centre.scale (a : Centre f A) (x : ℂ) : Centre f (x • A) := by
  refine ⟨by rw [transpose_smul,a.symm],?_⟩
  intro i h j k
  change act _ _ _=act _ _ _
  rw [Sliding.scale,Sliding.scale,(a.slide i h).site j k]

theorem Centre.plus (a : Centre f A) (b : Centre f B) : Centre f (A+B) := by
  refine ⟨by rw [transpose_add,a.symm,b.symm],?_⟩
  intro i h j k
  change act _ _ _=act _ _ _
  rw [linear,linear,(a.slide i h).site j k,(b.slide i h).site j k]

theorem Centre.sub (a : Centre f A) (b : Centre f B) : Centre f (A-B) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using a.plus (b.scale (-1))

theorem Centre.mul (a : Centre f A) (b : Centre f B) (h : Commute A B) : Centre f (A*B) :=
  ⟨by rw [transpose_mul,a.symm,b.symm,h.eq],
    fun i k => (a.slide i k).mul (b.slide i k) h⟩

theorem Centre.power (a : Centre f A) (k : ℕ) : Centre f (A^k) := by
  induction k with
  | zero => rw [pow_zero];exact unit f
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul a ((Commute.refl _).pow_left k)

variable (f)
def space : Submodule ℂ (Matrix D D ℂ) where
  carrier := {A | Centre f A}
  zero_mem' := by change Centre f 0; simpa only [zero_smul] using (unit f).scale 0
  add_mem' := fun a b => Centre.plus a b
  smul_mem' := fun c _ a => Centre.scale a c

def algebra (u : reachable f=⊤) : Subalgebra ℂ (Matrix D D ℂ) where
  carrier := space f
  add_mem' := (space f).add_mem
  mul_mem' := fun a b => Centre.mul a b (Centre.commute a b u)
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (unit f).scale c

theorem abelian (u : reachable f=⊤) (x y : algebra f u) : x*y=y*x :=
  Subtype.ext (Centre.commute x.property y.property u).eq

end Holant.Framework.Sliding
