import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Field.IsField

/-!
# Arithmetic presentations of finite extensions

A multiplication tensor and a unit vector determine the arithmetic
on a finite vector space. The validation predicate quantifies only
over vectors of that fixed dimension. Uniqueness of finite-field
extensions identifies any successful presentation with the desired
extension over the given ground field.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Extension
open Module

abbrev Vec (n : ℕ) (K : Type) := Fin n → K
abbrev Table (n : ℕ) (K : Type) := Vec n K × (Fin n → Fin n → Vec n K)

variable {K L : Type} {n : ℕ} [Field K]

def product (t : Table n K) (u v : Vec n K) : Vec n K :=
  fun k => ∑ i, ∑ j, u i * v j * t.2 i j k

theorem distribute (t : Table n K) (u v w : Vec n K) :
    product t u (v+w) = product t u v + product t u w := by
  ext i
  simp [product,mul_add,add_mul,Finset.sum_add_distrib]

theorem scale (t : Table n K) (k : K) (u v : Vec n K) :
    product t (k • u) v = k • product t u v := by
  ext i
  simp [product,Finset.mul_sum,mul_assoc]

def Valid (t : Table n K) : Prop :=
  t.1 ≠ 0 ∧ (∀ x, product t t.1 x = x) ∧
    (∀ x y, product t x y = product t y x) ∧
    (∀ x y z, product t (product t x y) z = product t x (product t y z)) ∧
    ∀ x, x = 0 ∨ ∃ y, product t x y = t.1

variable [Field L] [Algebra K L]
structure Coordinates (t : Table n K) (L : Type) [Field L] [Algebra K L] where
  decode : Vec n K ≃ L
  zero : decode 0 = 0
  one : decode t.1 = 1
  plus : ∀ u v, decode (u+v) = decode u + decode v
  times : ∀ u v, decode (product t u v) = decode u * decode v
  base : ∀ k : K, decode (k • t.1) = algebraMap K L k

variable {t : Table n K}

theorem Coordinates.valid (a : Coordinates t L) : Valid t := by
  refine ⟨fun e => one_ne_zero (a.one.symm.trans ((congrArg a.decode e).trans a.zero)),?_,?_,?_,?_⟩
  · intro x
    apply a.decode.injective
    rw [a.times,a.one,one_mul]
  · intro x y
    apply a.decode.injective
    rw [a.times,a.times,mul_comm]
  · intro x y z
    apply a.decode.injective
    simp only [a.times,mul_assoc]
  · intro x
    by_cases h : x = 0
    · exact Or.inl h
    · have k : a.decode x ≠ 0 := (a.zero ▸ a.decode.injective.ne h)
      refine Or.inr ⟨a.decode.symm (a.decode x)⁻¹,a.decode.injective ?_⟩
      rw [a.times,Equiv.apply_symm_apply,a.one,mul_inv_cancel₀ k]

def Carrier (_t : Table n K) := Vec n K

instance : AddCommGroup (Carrier t) := inferInstanceAs (AddCommGroup (Vec n K))
instance : Module K (Carrier t) := inferInstanceAs (Module K (Vec n K))

@[instance_reducible] def ring (h : Valid t) : CommRing (Carrier t) where
  __ := (inferInstance : AddCommGroup (Carrier t))
  one := t.1
  mul := product t
  mul_assoc := h.2.2.2.1
  mul_comm := h.2.2.1
  one_mul := h.2.1
  mul_one := fun x => (h.2.2.1 x _).trans (h.2.1 x)
  left_distrib := distribute t
  right_distrib x y z := by
    change product t (x+y) z = product t x z + product t y z
    exact (h.2.2.1 (x+y) z).trans ((distribute t z x y).trans
      (congrArg₂ (· + ·) (h.2.2.1 z x) (h.2.2.1 z y)))
  zero_mul x := by
    change product t 0 x = 0
    ext
    simp [product]
  mul_zero x := by
    change product t x 0 = 0
    ext
    simp [product]

set_option maxHeartbeats 800000 in
theorem present [Finite K] [NeZero n] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hn : Module.finrank K L = n) (h : Valid t) : Nonempty (Coordinates t L) := by
  let R := ring h
  have F : IsField (Carrier t) :=
    ⟨⟨t.1,0,h.1⟩,h.2.2.1,fun {a} e => (h.2.2.2.2 a).resolve_left e⟩
  let W : Field (Carrier t) := F.toField
  let A : Algebra K (Carrier t) :=
    Algebra.ofModule (R := K) (A := Carrier t) (fun k u v => scale t k u v)
      (fun k u v => (h.2.2.1 u (k • v)).trans ((scale t k v u).trans
        (congrArg (fun x => k • x) (h.2.2.1 v u))))
  have hv : Module.finrank K (Carrier t) = n :=
    (Module.finrank_fintype_fun_eq_card K).trans (Fintype.card_fin n)
  let f := (FiniteField.algEquivExtension K p n (Carrier t) hv).trans
    (FiniteField.algEquivExtension K p n L hn).symm
  refine ⟨⟨f.toEquiv,map_zero f,map_one f,map_add f,map_mul f,?_⟩⟩
  intro k
  exact f.commutes k

end Holant.Oracle.Extension
