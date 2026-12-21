import Framework.Counterweights

/-! Explicit linear size of a balanced auxiliary matching. The cost counts vertices and edges, with no restriction on the maximum arity of the original input. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Plans


variable {I V E : Type} {r : I → ℕ} {l : V → I} (p : ℕ)

abbrev Aux (r : I → ℕ) (l : V → I) (s : V → Bool) :=
  Lower (sides p r l s) (blanks p r) (expanded p r l)

def cost (v e : ℕ) := e+(2*p+1)*(v+(2*e+2*p*v))

theorem match_bound [Fintype V] {l' : V → Option I} (s : V → Bool) :
    Fintype.card (Lower s (blanks p r) l') ≤ 2*p*Fintype.card V := by
  apply (Fintype.card_subtype_le _).trans
  simp only [Slots,Fintype.card_sigma,Fintype.card_fin]
  calc
    _ ≤ ∑ _v : V, 2*p := Finset.sum_le_sum (fun _ _ => Nat.sub_le _ _)
    _ = _ := by simp [mul_comm]

theorem size [Fintype V] [Fintype E] (w : Layout r l E) (s : V → Bool) :
    Fintype.card (V ⊕ Dummies p r l)+Fintype.card (E ⊕ Aux p r l s)
      ≤ cost p (Fintype.card V) (Fintype.card E) := by
  rw [Fintype.card_sum (α := E)]
  calc
    _ ≤ Fintype.card (V ⊕ Dummies p r l)+(Fintype.card E+
        2*p*Fintype.card (V ⊕ Dummies p r l)) :=
      Nat.add_le_add_left (Nat.add_le_add_left (match_bound p (sides p r l s)) _) _
    _ = Fintype.card E+(2*p+1)*(Fintype.card V+Fintype.card (Dummies p r l)) := by
      rw [Fintype.card_sum];ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left (dummy_count p w) _)) _

end Holant.Framework.Plans
