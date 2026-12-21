import Framework.FilledMenu
import Framework.SubdivisionValue

/-! When all degrees are bounded by r, pad every vertex to r. One blank vertex of the opposite color per data vertex balances the auxiliary ports. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.FixedLift
open Plans OddLift Filling

variable {D V E : Type} (F : Alphabet D) (r : ℕ)

def deficit (i : Tags F) := r - degree F.degree i

def small : Prop := 2 ≤ r ∧ ∀ i, F.arity i ≤ r

theorem exact_length (k : small F r) (i : Tags F) :
    degrees F (deficit F r) i=r := by
  change degree F.degree i+(r-degree F.degree i)=r
  apply Nat.add_sub_of_le
  rcases i with _|(_|j)
  · exact Nat.zero_le r
  · exact k.1
  exact k.2 j

def sides (s : V → Bool) : V ⊕ V → Bool := Sum.elim s (fun v => !(s v))

variable [Fintype V] [Fintype E] {l : V → F.Label}

theorem total_zero (k : small F r) (s : V → Bool) :
    excess (degrees F (deficit F r)) (extra V l) (sides s)=0 := by
  rw [excess,Fintype.sum_sum_type]
  simp only [exact_length F r k,sides,Sum.elim_inl,Sum.elim_inr,opposite,mul_neg,
    Finset.sum_neg_distrib,add_neg_cancel]

theorem balance (k : small F r) {p : Layout F.degree l E} {s : V → Bool} (h : Colored p s) :
    excess (deficit F r) (extra V l) (sides s)=0 := by
  have i : excess (degree F.degree) (extra V l) (sides s)=0 :=
    balanced (remains V p h _)
  have t := total_zero F r (l := l) k s
  simp only [excess,degrees,Pi.add_apply,Nat.cast_add,add_mul,Finset.sum_add_distrib] at t i
  rwa [i,zero_add] at t

theorem blank_bound (s : V → Bool) :
    Fintype.card (Lower (sides s) (deficit F r) (extra V l)) ≤ r*(Fintype.card V+Fintype.card V) := by
  apply (Fintype.card_subtype_le _).trans
  simp only [Slots,Fintype.card_sigma,Fintype.card_fin]
  calc
    _ ≤ ∑ _v : V ⊕ V, r := Finset.sum_le_sum (fun _ _ => Nat.sub_le _ _)
    _ = _ := by simp [Fintype.card_sum,mul_comm]

end Holant.Framework.FixedLift
