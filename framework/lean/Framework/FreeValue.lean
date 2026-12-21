import Framework.ReducedEnds

/-! Suppression formula at the level of assignments. Restriction to the edge classes having data ends has constant fiber size, one factor of the state cardinality per erased cycle. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.FreeLoops


open scoped Classical
variable {S H E D : Type} (p : Ends S H E)
variable [Fintype S] [Fintype H] [Fintype E] [Fintype D] [DecidableEq D]
variable [Fintype (Live p)] [Fintype (Dropped p)] [DecidableEq (Live p)] [DecidableEq E]

theorem suppress (f : (S → D) → ℂ) :
    (∑ z : E → D, f (fun i => z (p (.inl i)).1) *
      ∏ j, (if z (left p j)=z (right p j) then (1:ℂ) else 0)) =
    (Fintype.card D : ℂ)^Fintype.card (Dropped p) *
      ∑ u : Live p → D, f (fun i => u (reduced p i).1) := by
  let _ := Fintype.ofFinite (Component p)
  let e : (Component p → D) ≃ (Live p → D) × (Dropped p → D) :=
    Equiv.piEquivPiSubtypeProd (used p) (fun _ => D)
  rw [Equalities.collapse (left p) (right p) (fun z => f (fun i => z (p (.inl i)).1))]
  calc
    _ = ∑ y : (Live p → D) × (Dropped p → D), f (fun i => y.1 (atEnd p i)) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      change (∑ _ : Dropped p → D, f (fun i => z (atEnd p i)))=_
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,nsmul_eq_mul,Nat.cast_pow]
      rfl

end Holant.Framework.FreeLoops
