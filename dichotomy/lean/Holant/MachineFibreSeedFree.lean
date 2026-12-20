import Holant.MachineFibreSeedBond

/-! Padding by a singleton creates no new bond. In this transfer the numerical
predicate need only know the distinction between one and higher dimensions. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Seed

variable {I U : Type} {D : U → Type} [∀ k,Fintype (D k)] [∀ k,Nonempty (D k)]

theorem free_transport (number : I → U) (inj : Function.Injective number)
    (padding : ∀ k,(∀ i,number i ≠ k) → Subsingleton (D k))
    (bond : I → I → Prop) (read : ∀ k l : U,k ≠ l → (D k ≃ D l) → Prop)
    (different : ∀ i j,bond i j → i ≠ j)
    (same : ∀ i j,bond i j → Fintype.card (D (number i)) = Fintype.card (D (number j)))
    (away : ∀ k l h a,read k l h a → Fintype.card (D k) ≠ 1)
    (correct : ∀ i j,i ≠ j → ∀ h a,read (number i) (number j) h a ↔ bond i j)
    (i : I) :
    (∀ k h a,¬ read (number i) k h a) ↔ (∀ j,¬ bond i j) := by
  classical
  constructor
  · intro free j paired
    have h := different i j paired
    let a := Fintype.equivOfCardEq (same i j paired)
    exact free (number j) (inj.ne h) a ((correct i j h (inj.ne h) a).mpr paired)
  · intro free k h a test
    by_cases hit : ∃ j,number j = k
    · obtain ⟨j,rfl⟩ := hit
      exact free j ((correct i j (fun c => h (congrArg number c)) h a).mp test)
    · have u : Subsingleton (D k) := padding k (fun j hj => hit ⟨j,hj⟩)
      have one : Fintype.card (D k) = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary _,fun _ => u.elim _ _⟩
      exact away _ _ _ _ test ((Fintype.card_congr a).trans one)

end Holant.Oracle.Chart.Seed
