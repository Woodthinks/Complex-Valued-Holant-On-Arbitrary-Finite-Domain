import Holant.ChannelFlagLocalAct
import Holant.ChannelFlagTransfer

/-!
# Equations for a failure of dual admissibility

The real weights enter only through a set of forbidden coordinates
and a selected negative coordinate. The extra coordinate of the
point is a witness for the nonzero value of the transformed dual.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Local

open Matrix Finset
open scoped Classical ComplexConjugate

variable {K I D : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

namespace Test

abbrev Slot (I D : Type) := I × Bool × D × D
abbrev Var (I D : Type) := Option (Slot I D)
abbrev Idx (I D : Type) := Slot I D ⊕ Slot I D ⊕ (I → D) ⊕ Unit

variable (p : I → D → D) (S : Set (I → D)) (y : I → D)
    {R : Type} [CommRing R]

def frame (x : Var I D → R) (b : Bool) : Family R I D :=
  fun i => Matrix.of fun j k => x (some (i,b,j,k))

def contra (x : Var I D → R) : Family R I D := fun i => (frame x true i)ᵀ

def terms (f d : Data R I D) (x : Var I D → R) : Idx I D → R
  | .inl (i,b,j,k) =>
    (frame x b i * frame x (!b) i) j k - (1 : Matrix D D R) j k
  | .inr (.inl (i,b,j,k)) => if p i j = p i k then 0 else frame x b i j k
  | .inr (.inr (.inl z)) => if z ∈ S then action (frame x false) f z else 0
  | .inr (.inr (.inr _)) => action (contra x) d y * x none - 1

theorem map_terms {L : Type} [CommRing L] (φ : R →+* L)
    (f d : Data R I D) (x : Var I D → R) :
    ∀ i, φ (terms p S y f d x i) = terms p S y (φ ∘ f) (φ ∘ d) (φ ∘ x) i := by
  rintro (⟨i,b,j,k⟩|⟨i,b,j,k⟩|z|u)
  · by_cases h : j = k <;> simp [terms,frame,Matrix.mul_apply,Matrix.one_apply,h]
  · by_cases h : p i j = p i k <;> simp [terms,frame,h]
  · by_cases h : z ∈ S <;> simp [terms,action,kernel,frame,h]
  · simp [terms,action,kernel,contra,frame]

open MvPolynomial

def system (f d : Data R I D) : Set (MvPolynomial (Var I D) R) :=
  Set.range (terms p S y (C ∘ f) (C ∘ d) X)

def Bad (f d : Data K I D) : Prop :=
  ∃ g : Physical.Group K I D, Physical.Respects p g ∧
    (∀ z ∈ S, action (plain g) f z = 0) ∧ action (opposite g) d y ≠ 0

def coordinates (g : Physical.Group K I D) (s : K) : Var I D → K
  | none => s
  | some (i,b,j,k) => if b then (g i).inv j k else (g i).val j k

theorem bad_iff (f d : Data K I D) :
    Bad p S y f d ↔ ∃ x, ∀ i, terms p S y f d x i = 0 := by
  constructor
  · rintro ⟨g,hg,hz,hn⟩
    refine ⟨coordinates g (action (opposite g) d y)⁻¹,?_⟩
    rintro (⟨i,b,j,k⟩|⟨i,b,j,k⟩|z|u)
    · apply sub_eq_zero.mpr
      cases b
      · exact congrArg (fun M : Matrix D D K => M j k) (g i).val_inv
      · exact congrArg (fun M : Matrix D D K => M j k) (g i).inv_val
    · rw [terms]
      split
      · rfl
      rename_i h
      cases b
      · exact not_ne_iff.mp fun e => h ((hg i).1 j k e)
      · exact not_ne_iff.mp fun e => h ((hg i).2 j k e)
    · rw [terms]
      split
      · rename_i e
        exact hz z e
      · rfl
    · exact sub_eq_zero.mpr (mul_inv_cancel₀ hn)
  · rintro ⟨x,hx⟩
    have inv (i : I) (b : Bool) : frame x b i * frame x (!b) i = 1 := by
      ext j k
      exact sub_eq_zero.mp (hx (.inl (i,b,j,k)))
    have block (i : I) (b : Bool) : Fiber.Stays (p i) (frame x b i) := by
      intro j k h
      by_contra e
      exact h (by simpa only [terms,ite_eq_right e] using hx (.inr (.inl (i,b,j,k))))
    let g : Physical.Group K I D := fun i => ⟨frame x false i, frame x true i,inv i false,inv i true⟩
    refine ⟨g,fun i => ⟨block i false,block i true⟩,?_,?_⟩
    · intro z e
      change action (frame x false) f z = 0
      simpa only [terms,ite_eq_left e] using hx (.inr (.inr (.inl z)))
    · have hn := sub_eq_zero.mp (hx (.inr (.inr (.inr ()))))
      exact left_ne_zero_of_mul (hn.trans_ne one_ne_zero)

theorem witness_iff (f d : Data R I D) (φ : R →+* K) :
    Extension.Witness (system p S y f d) φ ↔ Bad p S y (φ ∘ f) (φ ∘ d) := by
  rw [bad_iff]
  refine exists_congr (fun x => ?_)
  have he (i : Idx I D) : eval₂ φ x (terms p S y (C ∘ f) (C ∘ d) X i) =
      terms p S y (φ ∘ f) (φ ∘ d) x i := by
    have e := map_terms p S y (eval₂Hom φ x) (C ∘ f) (C ∘ d) X i
    simp only [Function.comp_def,coe_eval₂Hom,eval₂_C,eval₂_X] at e
    exact e
  simp only [system,Set.forall_mem_range,he]

end Test

end Local
end Holant.Channel.Filtration