import Holant.ManyWireRankStrata
import Holant.Whole

/-! Closing all but two colors by the identity matching. A cover of the
remaining four ends lifts to a cover of the whole color set that leaves
each internal color on its original sheet. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Many.SealPorts

variable {E C D : Type} (q : E ⊕ Bool ≃ C)

/-- The two colors not traced out. -/
def boundaryColors : Bool ↪ C where
  toFun a := q (.inr a)
  inj' _ _ h := Sum.inr.inj (q.injective h)

/-- Fill the internal colors with one assignment and the two external
colors with the specified ordered pair. -/
def assemble (z : E → D) (x : D × D) : C → D :=
  fun c => Sum.elim z (fun a => if a then x.2 else x.1) (q.symm c)

abbrev liftCover (b : Cover) : Sheets C where
  n := b.n
  wire c := Sum.elim (fun _ => Equiv.refl _) b.perm (q.symm c)

private def assignments (I : Type) :
    ((I → Bool → D) × (I → E → D)) ≃ (I → C → D) where
  toFun u i c := Sum.elim (u.2 i) (u.1 i) (q.symm c)
  invFun z := (fun i a => z i (q (.inr a)), fun i e => z i (q (.inl e)))
  left_inv := by
    intro u
    apply Prod.ext <;> funext i a <;> simp
  right_inv := by
    intro z
    funext i c
    obtain ⟨a,rfl⟩ := q.surjective c
    cases a <;> simp

variable [Fintype E] [DecidableEq E] [Fintype D]

/-- Partial trace over the internal colors of the packed operator. -/
def closeInternal (T : Op C D) : Channel.Op (D × D) :=
  Matrix.of fun x y => ∑ z : E → D, T (assemble q z x) (assemble q z y)

theorem close_zero : closeInternal (D := D) q 0 = 0 := by
  ext x y
  simp [closeInternal]

variable [Fintype C] [DecidableEq C]

theorem closing_value (T : Op C D) (b : Cover) :
    b.value (fourOfGate (closeInternal q T)) = (liftCover q b).value T := by
  rw [Cover.value_eq_sum, value_formula]
  unfold Wiring.coverSum
  rw [← (assignments (D := D) q (Fin b.n)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (∏ i : Fin b.n, ∑ z : E → D,
    T (assemble q z (x i false,x i true))
      (assemble q z (x (b.π i) false,x (b.η i) true))) = _
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => Finset.prod_congr rfl fun i _ => ?_
  apply congrArg₂ (fun u v => T u v) <;> funext c <;>
    obtain ⟨a,rfl⟩ := q.surjective c <;>
    rcases a with e | (_|_) <;>
    simp [assemble,assignments,liftCover,Cover.perm]

end Holant.Many.SealPorts
