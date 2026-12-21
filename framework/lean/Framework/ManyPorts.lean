import Framework.ChargeTest
import Framework.Cuts

/-! Bending a bundle of ordered input and output wires in the charge
test. The same monoid controls every finite width. -/
set_option autoImplicit false
set_option maxHeartbeats 910000
noncomputable section
namespace Holant.Framework.Letters
open Matrix Charge CapBasis
variable {D I A : Type} [Fintype D] [Fintype I] (S : Letters D I)

def positions (s t : A → I) := fun p : A × Bool => S.ends (s p.1) (t p.1) p.2

def slots (A D : Type) : ((A → D) × (A → D)) ≃ (A × Bool → D) where
  toFun x p := if p.2 then x.2 p.1 else x.1 p.1
  invFun y := (fun a => y (a,false),fun a => y (a,true))
  left_inv _ := rfl
  right_inv y := by funext ⟨a,b⟩; cases b <;> rfl

variable [Fintype A]

theorem positions_total [DecidableEq I] (s t : A → I) :
    total S.τ (S.positions s t) = ∑ a, (letter S.τ (s a) - letter S.τ (t a)) := by
  rw [total,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => S.difference _ _

def many [DecidableEq A] (M : Matrix (A → D) (A → D) ℂ) := tensor A S.V * M * tensor A S.U

theorem scale_pair (s t : A → I) (x y : A → D) :
    S.scale (S.τ ∘ t) *
      (∏ p : A × Bool, S.V (S.positions s t p) (slots A D (x,y) p)) =
        tensor A S.V s x * tensor A S.U y t := by
  rw [scale,Fintype.prod_prod_type,← Finset.prod_mul_distrib,tensor,tensor,of_apply,
    of_apply,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Fintype.prod_bool]
  change S.w (S.τ (t a)) * (S.V (S.τ (t a)) (y a) * S.V (s a) (x a))=_
  rw [← mul_assoc,S.end_cap,mul_comm]

variable [DecidableEq D] [DecidableEq A] {F : Alphabet D}

theorem read_many (G : Cut.Open F A) (s t : A → I) :
    S.many (Cut.transfer G) s t = S.scale (S.τ ∘ t) * S.read (S.positions s t) G.eval := by
  rw [S.read_apply,← (slots A D).sum_comp,Fintype.sum_prod_type,many,Matrix.mul_assoc,
    Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_apply,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_assoc (S.scale _) _ _,S.scale_pair]
  change _ = _ * Cut.transfer G x y
  ring

variable {S} [DecidableEq I]

theorem Projectors.many_test (p : S.Projectors F) (s t : A → I) :
    (∃ G : Cut.Open F A, S.many (Cut.transfer G) s t ≠ 0) ↔
       (∑ a, (letter S.τ (s a)-letter S.τ (t a))) ∈ S.charges F := by
  rw [← S.positions_total,← p.nonzero]
  exact exists_congr fun G => by rw [S.read_many,mul_ne_zero_iff,and_iff_right (S.scale_ne _)]

end Holant.Framework.Letters
