import Holant.ChannelFlagMatrixUnits

/-!
# Transporting the matrix-unit equations

All tested matrices have entries in the prime ring. Their expectations
commute with any ring homomorphism, including reduction to a residue
field where the nontrivial involution may have disappeared.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Channel.Filtration.Rigid.UnitTest
open Matrix Finset Controlled
open scoped Classical

variable {O L K I : Type} [CommRing O] [Field L] [Field K] [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]

def unit (O : Type) [CommRing O] (i : I) (a b : X i) : Matrix (Word X) (Word X) O :=
  Matrix.of fun x y => if ∀ j,j ≠ i → x j = y j then
    Matrix.single a b 1 (x i) (y i) else 0

omit [∀ i,Fintype (X i)] in
theorem read (φ : O →+* K) (i : I) (a b : X i) (x y : Word X) :
    φ (unit O i a b x y) = pin K i a b x y := by
  by_cases h : ∀ j,j ≠ i → x j = y j
  · rw [unit,Matrix.of_apply,ite_eq_left h,pin,Axes.axis_at i _ x y h]
    simp [Matrix.single_apply,apply_ite φ]
  simp [unit,h,pin,Axes.axis_away i _ x y h]

def atUnit (i : I) (a b : X i) (f : Word X → O) := unit O i a b *ᵥ f

theorem act (φ : O →+* K) (i : I) (a b : X i) (f : Word X → O) :
    φ ∘ atUnit i a b f = pin K i a b *ᵥ (φ ∘ f) := by
  funext x
  simp only [Function.comp_apply,atUnit,Matrix.mulVec,dotProduct,map_sum,map_mul,read]

variable {α : Type} [Fintype α]

theorem dot (φ : O →+* K) (d f : α → O) :
    φ (d ⬝ᵥ f) = (φ ∘ d) ⬝ᵥ (φ ∘ f) := by simp [dotProduct]

variable (φ : O →+* L) (hφ : Function.Injective φ) (ρ : O →+* K)
    (f d : Word X → O) (h : Uniform (φ ∘ f) (φ ∘ d))

include hφ h

theorem one (i : I) (x a b : X i) :
    (ρ ∘ d) ⬝ᵥ (pin K i a b *ᵥ (ρ ∘ f)) =
      ρ (d ⬝ᵥ atUnit i x x f) * (if a = b then 1 else 0) := by
  have he : d ⬝ᵥ atUnit i a b f = (d ⬝ᵥ atUnit i x x f) * (if a = b then 1 else 0) := by
    obtain ⟨c,_,hc⟩ := h.single i
    apply hφ
    simp only [map_mul,dot,act,pin,hc,pin_trace,apply_ite φ,map_one,map_zero]
    simp
  simpa only [dot,act,map_mul,apply_ite ρ,map_one,map_zero] using congrArg ρ he

theorem pair (i j : I) (hne : i ≠ j) (x : X i) (y : X j)
    (a b : X i) (p q : X j) :
    (ρ ∘ d) ⬝ᵥ (pin K i a b *ᵥ (pin K j p q *ᵥ (ρ ∘ f))) =
      ρ (d ⬝ᵥ atUnit i x x (atUnit j y y f)) *
      (if a = b then 1 else 0) * (if p = q then 1 else 0) := by
  have he : d ⬝ᵥ atUnit i a b (atUnit j p q f) =
      (d ⬝ᵥ atUnit i x x (atUnit j y y f)) *
      (if a = b then 1 else 0) * (if p = q then 1 else 0) := by
    obtain ⟨c,hc⟩ := h.pair i j hne
    apply hφ
    simp only [map_mul,dot,act,pin,hc,pin_trace,apply_ite φ,map_one,map_zero]
    simp
  simpa only [dot,act,map_mul,apply_ite ρ,map_one,map_zero] using congrArg ρ he

end Holant.Channel.Filtration.Rigid.UnitTest
