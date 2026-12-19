import Holant.ChannelFlagFactorLifts

/-!
# Separation of the surviving mass

The one contraction of a whole fine tuple simultaneously certifies
an integral chart for both arrays, nonzero pairing of the unpaired
factor, and the invertible reduction of every pair matrix.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace Holant.Channel.Filtration.Rigid.Pieces

open Matrix Finset
open scoped Classical

variable {O K J R : Type} [CommRing O] [Field K]
    [Fintype J] [DecidableEq J] [Fintype R] {X Y : J → Type}
    [∀ j,Fintype (X j)] [∀ j,Fintype (Y j)]
    {ρ : O →+* K}

def mass (f g : Data O R X Y) := ∑ r, ∑ x, ∑ y,g r x y * f r x y

theorem mass_product (f d : R → O) (P Q : Matrices O X Y) :
    mass (product f P) (product d Q) = (d ⬝ᵥ f) * ∏ j, Link.coupling (P j) (Q j) := by
  simp only [mass,product,Link.coupling,dotProduct,sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [Fintype.prod_sum (κ := X) (fun j a => ∑ b,Q j b a * P j b a),mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum (κ := Y) (fun j b => Q j b (x j) * P j b (x j)),mul_sum]
  exact sum_congr rfl fun y _ => by rw [prod_mul_distrib,mul_mul_mul_comm]

theorem pivot {h l : Data O R X Y} (hn : ρ (mass h l) ≠ 0) :
    ∃ r x y,ρ (h r x y) ≠ 0 ∧ ρ (l r x y) ≠ 0 := by
  simp only [mass,map_sum,map_mul] at hn
  obtain ⟨r,_,hr⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero hr
  obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero hx
  exact ⟨r,x,y,right_ne_zero_of_mul hy,left_ne_zero_of_mul hy⟩

theorem all_live {f d : R → O} {P Q : Matrices O X Y}
    (hn : ρ (mass (product f P) (product d Q)) ≠ 0) :
    ρ (d ⬝ᵥ f) ≠ 0 ∧ ∀ j,ρ (Link.coupling (P j) (Q j)) ≠ 0 := by
  rw [mass_product,map_mul,map_prod] at hn
  exact ⟨left_ne_zero_of_mul hn,fun j e => right_ne_zero_of_mul hn (prod_eq_zero (mem_univ j) e)⟩

end Holant.Channel.Filtration.Rigid.Pieces
