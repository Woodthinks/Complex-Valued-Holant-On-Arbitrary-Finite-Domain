import Framework.CyclicPorts

/-! Assignments on the used variables are in bijection with the states invariant under the simultaneous occurrence cycles. Every unused variable contributes one factor equal to the number of orbit choices. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Cyclic


open scoped Classical
variable {B S X : Type} (u : B → X)

abbrev Used := {i // i ∈ Set.range u}
abbrev Unused := {i // i ∉ Set.range u}

def applyUsed (z : Used u → S) (i : B) := z ⟨u i,i,rfl⟩

theorem faithful : Function.Injective (applyUsed u (S := S)) := by
  intro x y h
  funext t
  rcases t with ⟨_,i,rfl⟩
  exact congrFun h i

variable [Fintype B] [DecidableEq X]

theorem image (x : B → S) : x ∈ Set.range (applyUsed u) ↔ ∀ i, x (cycle u i)=x i := by
  constructor
  · rintro ⟨z,rfl⟩ i
    exact congrArg z (Subtype.ext (within u i))
  intro h
  let z : Used u → S := fun y => x (Classical.choose y.property)
  refine ⟨z,funext fun i => consistent u x h _ _ ?_⟩
  exact Classical.choose_spec (show u i ∈ Set.range u from ⟨i,rfl⟩)

variable [Fintype S] [Fintype X] [DecidableEq B]

theorem factor (f : (B → S) → ℂ) :
    (∑ z : X → S, f (z ∘ u))=(Fintype.card S : ℂ)^Nat.card (Unused u)*
      ∑ x : B → S, if ∀ i, x (cycle u i)=x i then f x else 0 := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ Set.range u) (fun _ => S)
  have t : (∑ z : Used u → S, f (applyUsed u z))=
      ∑ x : B → S, if ∀ i, x (cycle u i)=x i then f x else 0 := by
    apply Fintype.sum_of_injective _ (faithful u)
    · exact fun x k => ite_eq_right (fun h => k ((image u x).mpr h))
    intro z
    exact (ite_eq_left ((image u _).mp ⟨z,rfl⟩)).symm
  rw [← t]
  calc
    _ = ∑ y : (Used u → S) × (Unused u → S), f (applyUsed u y.1) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type,Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      change (∑ _ : Unused u → S, f (applyUsed u z))=_
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,nsmul_eq_mul,Nat.cast_pow,
        Nat.card_eq_fintype_card]

end Holant.Framework.Cyclic
