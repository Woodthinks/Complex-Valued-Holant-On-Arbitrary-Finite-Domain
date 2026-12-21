import Framework.PortLayouts

/-! A list of equality constraints presents a quotient of the variable set. Assignments on the quotient are exactly the assignments satisfying every constraint. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Equalities


variable {E H D : Type} (a b : H → E)

def related (x y : E) := ∃ j, x=a j ∧ y=b j
abbrev classes := Relation.EqvGen.setoid (related a b)
abbrev Class := Quotient (classes a b)
def cl : E → Class a b := Quotient.mk _

theorem same (j : H) : cl a b (a j)=cl a b (b j) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨j,rfl,rfl⟩)

theorem parallel {z : E → D} (h : ∀ j, z (a j)=z (b j)) (x y : E)
    (k : Relation.EqvGen (related a b) x y) : z x=z y := by
  induction k with
  | rel x y t => obtain ⟨j,rfl,rfl⟩ := t; exact h j
  | refl => rfl
  | symm _ _ _ u => exact u.symm
  | trans _ _ _ _ _ u v => exact u.trans v

def read (z : Class a b → D) : E → D := z ∘ cl a b

theorem injective : Function.Injective (read a b (D := D)) := by
  intro x y h
  funext t
  obtain ⟨i,rfl⟩ := Quotient.mk_surjective t
  exact congrFun h i

theorem image (z : E → D) : z ∈ Set.range (read a b) ↔ ∀ j, z (a j)=z (b j) := by
  constructor
  · rintro ⟨x,rfl⟩ j
    exact congrArg x (same a b j)
  intro k
  exact ⟨Quotient.lift z (parallel a b k),rfl⟩

theorem collapse [Fintype H] [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D]
    [Fintype (Class a b)] [DecidableEq (Class a b)] (f : (E → D) → ℂ) :
    (∑ z, f z * ∏ j, (if z (a j)=z (b j) then (1:ℂ) else 0)) =
      ∑ x, f (read a b x) := by
  symm
  apply Fintype.sum_of_injective _ (injective a b)
  · intro z k
    rw [image] at k
    obtain ⟨j,t⟩ := not_forall.mp k
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [ite_eq_right t]),mul_zero]
  intro x
  rw [Finset.prod_eq_one (fun j _ => ite_eq_left ((image a b _).mp ⟨x,rfl⟩ j)),mul_one]

end Holant.Framework.Equalities
