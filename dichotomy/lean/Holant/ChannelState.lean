import Holant.ChannelAtoms
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# State-adapted primitive projections

The restricted state has a unique trace representative in a matrix star
algebra. For a state-preserving bimodule projection the commutant of this
representative inside the algebra is also the commutant of the full state.
This gives a common basis for the quantum labels on opposite sides of a cut.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


namespace Corners

variable [DecidableEq X] {A : SA X} {P Q H D : Op X}

def traceForm (A : SA X) (D : Op X) : Module.Dual ℂ A where
  toFun B := trace (D * B.val)
  map_add' B C := by
    change trace (D * (B.val + C.val)) = _
    rw [Matrix.mul_add, Matrix.trace_add]
  map_smul' c B := by
    change trace (D * (c • B.val)) = c • trace (D * B.val)
    rw [Matrix.mul_smul, Matrix.trace_smul]

def traceEmbedding (A : SA X) : A →ₗ[ℂ] Module.Dual ℂ A where
  toFun D := traceForm A D.val
  map_add' D E := by
    ext B
    change trace ((D.val + E.val) * B.val) = trace (D.val * B.val) + trace (E.val * B.val)
    rw [Matrix.add_mul, Matrix.trace_add]
  map_smul' c D := by
    ext B
    change trace ((c • D.val) * B.val) = c • trace (D.val * B.val)
    rw [Matrix.smul_mul, Matrix.trace_smul]

omit [DecidableEq X] in
theorem trace_unique {B C : Op X} (h : ∀ Z : Op X, trace (B * Z) = trace (C * Z)) :
    B = C := by
  apply sub_eq_zero.mp
  apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
  rw [Matrix.sub_mul, Matrix.trace_sub, h, sub_self]

theorem trace_unique_in {B C : Op X} (hb : B ∈ A) (hc : C ∈ A)
    (h : ∀ Z ∈ A, trace (B * Z) = trace (C * Z)) : B = C := by
  apply sub_eq_zero.mp
  apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
  rw [Matrix.sub_mul, Matrix.trace_sub, h (B - C)ᴴ (star_mem (A.sub_mem hb hc)), sub_self]

theorem traceEmbedding_bijective (A : SA X) : Function.Bijective (traceEmbedding A) := by
  let : FiniteDimensional ℂ A := inferInstanceAs (FiniteDimensional ℂ A.toSubalgebra.toSubmodule)
  have hi : Function.Injective (traceEmbedding A) := by
    intro B C h
    exact Subtype.ext (trace_unique_in B.property C.property
      (fun Z hz => DFunLike.congr_fun h (⟨Z,hz⟩ : A)))
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hi⟩

/-- The unique trace representative, with Hermiticity inherited from the state. -/
theorem representative (A : SA X) (hd : D.IsHermitian) :
    ∃ H ∈ A, H.IsHermitian ∧ ∀ B ∈ A, trace (H * B) = trace (D * B) := by
  obtain ⟨H,he⟩ := (traceEmbedding_bijective A).surjective (traceForm A D)
  have hr : ∀ B ∈ A, trace (H.val * B) = trace (D * B) :=
    fun B hb => DFunLike.congr_fun he (⟨B,hb⟩ : A)
  refine ⟨H.val,H.property,?_,hr⟩
  apply trace_unique_in (show H.valᴴ ∈ A from star_mem H.property) H.property
  intro B hb
  have he' := congrArg star (hr Bᴴ (star_mem hb))
  rw [← Matrix.trace_conjTranspose, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hd.eq,
    Matrix.trace_mul_comm B, Matrix.trace_mul_comm B] at he'
  exact he'.trans (hr _ hb).symm

/-- A state-preserving conditional expectation in concrete matrix coordinates. -/
structure Preserves (A : SA X) (D : Op X) (E : Op X → Op X) : Prop where
  image : ∀ B, E B ∈ A
  keeps_trace : ∀ B, Matrix.trace (D * E B) = Matrix.trace (D * B)
  mul_left : ∀ P ∈ A, ∀ B, E (P * B) = P * E B
  mul_right : ∀ P ∈ A, ∀ B, E (B * P) = E B * P

variable {E : Op X → Op X}

theorem Preserves.commutes (e : Preserves A D E) (hp : P ∈ A)
    (h : ∀ B ∈ A, trace (D * (P * B)) = trace (D * (B * P))) : D * P = P * D := by
  apply trace_unique
  intro B
  rw [Matrix.mul_assoc, Matrix.mul_assoc P, Matrix.trace_mul_comm P, Matrix.mul_assoc,
    ← e.keeps_trace (P * B), ← e.keeps_trace (B * P), e.mul_left P hp, e.mul_right P hp]
  exact h _ (e.image B)

theorem Preserves.atomic (e : Preserves A D E) (hd : D.IsHermitian) :
    ∃ s, Atomic A D 1 s := by
  obtain ⟨H,hm,hh,hr⟩ := representative A hd
  obtain ⟨s,hs⟩ := full_atomic hm hh
  refine ⟨s,hs.atom,?_,hs.inside,hs.orth,hs.total⟩
  intro P hp
  have hm' := (hs.atom P hp).mem
  apply e.commutes hm'
  intro B hb
  rw [← hr _ (A.mul_mem hm' hb), ← hr _ (A.mul_mem hb hm'), ← Matrix.mul_assoc,
    hs.commutes P hp, Matrix.mul_assoc, Matrix.trace_mul_comm P, Matrix.mul_assoc]

variable [DecidableEq Y] {V : K → Matrix X Y ℂ}

theorem expectation_state (h : Supported V) :
    Preserves (fixed h) (sigma V) (expectation h) where
  image := expectation_fixed h
  keeps_trace := expectation_preserves h
  mul_left _ := expectation_mul_left h
  mul_right _ := expectation_mul_right h

theorem fixed_atomic (h : Supported V) :
    ∃ s, Atomic (fixed h) (sigma V) 1 s :=
  (expectation_state h).atomic h.target.isHermitian

end Corners
end Holant.Channel