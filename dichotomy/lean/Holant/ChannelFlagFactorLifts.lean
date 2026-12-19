import Holant.ChannelFlagPairReduction

/-!
# Recovering integral factors from a unit coefficient

Choose one coefficient of the whole product whose residue is nonzero.
Vary only one factor at a time and divide by this same unit. This
recovers integral matrices in the desired projective classes without
requiring the original unitary matrices to be integral.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace Holant.Channel.Filtration.Rigid

open Matrix Finset
open scoped Classical
namespace Pieces

abbrev Data (O R : Type) {J : Type} (X Y : J → Type) :=
  R → (∀ j,X j) → (∀ j,Y j) → O

abbrev Matrices (O : Type) {J : Type} (X Y : J → Type) :=
  ∀ j,Matrix (Y j) (X j) O

variable {O L K J R : Type} [CommRing O] [Field L] [Field K]
   [Fintype J] [DecidableEq J] {X Y : J → Type}
   {φ : O →+* L} {ρ : O →+* K}

def product (f : R → O) (P : Matrices O X Y) : Data O R X Y :=
  fun r x y => f r * ∏ j,P j (y j) (x j)

def Factor (φ : O →+* L) (h : Data O R X Y) (f : R → L)
    (P : Matrices L X Y) :=
  ∀ r x y,φ (h r x y) = product f P r x y

omit [DecidableEq J] in
theorem product_map (f : R → O) (P : Matrices O X Y)
    (r : R) (x : ∀ j,X j) (y : ∀ j,Y j) :
    φ (product f P r x y) = product (φ ∘ f) (fun j => (P j).map φ) r x y := by
  simp [product]

variable {h : Data O R X Y} {f : R → L} {P : Matrices L X Y}
    {r : R} {x : ∀ j,X j} {y : ∀ j,Y j}

theorem step (hf : Factor φ h f P) (r : R) (x : ∀ j,X j) (y : ∀ j,Y j)
    (j : J) (b : Y j) (a : X j) :
    φ (h r (Function.update x j a) (Function.update y j b)) * P j (y j) (x j) =
      φ (h r x y) * P j b a := by
  rw [hf,hf,product,product,← mul_prod_erase _ _ (mem_univ j),
    ← mul_prod_erase _ (fun i => P i (y i) (x i)) (mem_univ j)]
  simp only [Function.update_self]
  have eq : (∏ i ∈ univ.erase j,P i (Function.update y j b i) (Function.update x j a i)) =
      ∏ i ∈ univ.erase j,P i (y i) (x i) := by
    exact prod_congr rfl fun i hi => by simp [(mem_erase.mp hi).1]
  rw [eq]
  ring

theorem Factor.integral (hφ : Function.Injective φ)
    (hρ : ∀ z,ρ z ≠ 0 → IsUnit z) (hf : Factor φ h f P)
    (hn : ρ (h r x y) ≠ 0) :
    ∃ (g : R → O) (Q : Matrices O X Y), h = product g Q ∧
      (∃ c : L,c ≠ 0 ∧ φ ∘ g = c • f) ∧
      ∀ j,∃ d : L,(Q j).map φ = d • P j := by
  let u := (hρ _ hn).unit.inv
  have hu : u * h r x y = 1 := (hρ _ hn).unit.inv_val
  have hh : φ (h r x y) ≠ 0 := fun he =>
    hn ((congrArg ρ (hφ (he.trans (map_zero φ).symm))).trans (map_zero ρ))
  let z : J → L := fun j => P j (y j) (x j)
  have hc : ∏ j,z j ≠ 0 := right_ne_zero_of_mul ((hf r x y).symm.trans_ne hh)
  have hz (j) : z j ≠ 0 := fun e => hc (prod_eq_zero (mem_univ j) e)
  let Q : Matrices O X Y := fun j => Matrix.of fun b a =>
    u * h r (Function.update x j a) (Function.update y j b)
  have eq (j) : (Q j).map φ = (z j)⁻¹ • P j := by
    ext b a
    apply mul_left_cancel₀ (hz j)
    change z j * φ (u * h r (Function.update x j a) (Function.update y j b)) =
      z j * ((z j)⁻¹ * P j b a)
    rw [mul_inv_cancel_left₀ (hz j),map_mul,mul_comm, mul_assoc]
    unfold z
    rw [step hf,← mul_assoc,← map_mul,hu,map_one,one_mul]
  let g := fun i => h i x y
  have hg : φ ∘ g = (∏ j,z j) • f := by
    funext i
    exact (hf i x y).trans (mul_comm _ _)
  refine ⟨g,Q,?_,⟨_,hc,hg⟩,fun j => ⟨_,eq j⟩⟩
  funext i a b
  apply hφ
  rw [hf,product_map,hg]
  simp only [product,eq,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,prod_mul_distrib,
    prod_inv_distrib]
  rw [mul_mul_mul_comm, mul_inv_cancel₀ hc,one_mul]

end Pieces
end Holant.Channel.Filtration.Rigid
