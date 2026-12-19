import Holant.ClassicalRouteGuide

/-!
# Actual names of transfer maps

A compatible product sends the ambient identity to its output
projection. This fixes its scalar. Both endpoints can also be read
from the operator itself, because its action is supported on the
corresponding pair of orthogonal matrix algebras.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display Transition

variable {I X K : Type} [Field K] [Fintype X]
  {P Q M : Matrix X X K} {A : MapOn X K} {p : Prop}

def imageId (A : MapOn X K) : Matrix X X K :=
  Matrix.of fun i j => ∑ a, A (i,j) (a,a)

theorem imageId_step (h : Step P Q M A p) : imageId A = P := by
  by_cases hp : p
  · obtain ⟨N,e,rfl⟩ := h.pure hp
    exact e.right
  rw [h.product hp]
  ext i j
  simp only [imageId,Z,Matrix.of_apply,← Finset.sum_mul,← Finset.mul_sum]
  change P i j * Q.trace * Q.trace⁻¹ = P i j
  rw [mul_assoc, mul_inv_cancel₀ h.finish.unit, mul_one]

theorem map_live (h : Step P Q M A p) : A ≠ 0 := by
  intro he
  exact h.start.unit (by rw [← imageId_step h,he];simp [imageId,Matrix.trace])

theorem last_anchor (h : Step P Q M A p) : A * Y Q = A := by
  by_cases hp : p
  · obtain ⟨N,e,rfl⟩ := h.pure hp
    rw [Y,C_mul_C,e.onQ',e.onQ]
  rw [h.product hp]
  have he := h.finish.square
  exact Z_mul_C P Q Q Q Q ⟨he,he,he,he⟩ h.finish

theorem anchor_orth {P Q : Matrix X X K} (h : P * Q = 0) :
    Y P * Y Q = 0 := by
  rw [Y,Y,C_mul_C,h]
  ext
  simp [C,conjugation]

theorem endpoints {J : Type} {M' : Matrix X X K} {q : Prop}
    {E : I → Matrix X X K} {F : J → Matrix X X K}
    (he : ∀ i j, i ≠ j → E i * E j = 0) (hf : ∀ i j, i ≠ j → F i * F j = 0)
    {i i' : I} {j j' : J} (h : Step (E i) (F j) M A p)
    (k : Step (E i') (F j') M' A q) : i = i' ∧ j = j' := by
  constructor
  · by_contra hi
    apply map_live h
    calc
      A = Y (E i) * (Y (E i') * A) := by rw [k.anchor,h.anchor]
      _ = 0 := by rw [← Matrix.mul_assoc,anchor_orth (he i i' hi),Matrix.zero_mul]
  by_contra hj
  apply map_live h
  calc
    A = (A * Y (F j)) * Y (F j') := by rw [last_anchor h,last_anchor k]
    _ = 0 := by rw [Matrix.mul_assoc,anchor_orth (hf j j' hj),Matrix.mul_zero]

variable [DecidableEq X]

def vector (T : Map X X) := pack (fold T)

omit [Fintype X] [DecidableEq X] in
theorem vector_injective : Function.Injective (vector (X := X)) := by
  intro A B h
  ext ⟨i,j⟩ ⟨k,l⟩
  exact congrFun h ((k,i),(l,j))

omit [Fintype X] [DecidableEq X] in
theorem vector_zero (A : Map X X) : vector A = 0 ↔ A = 0 :=
  ⟨fun e => vector_injective (show vector A = vector (0 : Map X X) from e),fun e => by subst A; rfl⟩

def Normalized (A : Map X X) : Prop :=
  A ≠ 0 → Support (imageId A)

omit [DecidableEq X] in
theorem normalized_step {P Q M : Op X} {A : Map X X} (h : Step P Q M A p) :
    Normalized A := fun _ => (imageId_step h).symm ▸ h.start

omit [DecidableEq X] in
theorem scalar_unique {A B : Map X X} (h : Normalized A) (k : Normalized B) (c : ℂ)
    (ha : A ≠ 0) (hb : B ≠ 0) (he : A = c • B) : A = B := by
  have he' : imageId A = c • imageId B := by
    ext i j
    simp only [he,imageId,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  have hc : c ≠ 0 := fun hz => ha (by rw [he,hz,zero_smul])
  have ht := (h ha).square
  rw [he',Matrix.smul_mul,Matrix.mul_smul,(k hb).square] at ht
  have hu := smul_right_injective _ hc ht
  have hr := congrArg Matrix.trace hu
  rw [Matrix.trace_smul,smul_eq_mul] at hr
  have ht' : c = 1 := mul_right_cancel₀ (k hb).unit (by rw [hr,one_mul])
  rw [he,ht',one_smul]

omit [DecidableEq X] in
theorem rigid_transfer {F : I → Map X X} (h : ∀ i, Normalized (F i)) :
    Rigid (fun i => vector (F i)) := by
  intro i j c hi hj he
  have ht : F i = c • F j := vector_injective he
  exact congrArg vector (scalar_unique (h i) (h j) c
    (mt (vector_zero _).mpr hi) (mt (vector_zero _).mpr hj) ht)

end Route

end Holant.Pauli

