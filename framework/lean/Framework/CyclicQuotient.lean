import Framework.CyclicIncidence

/-! A connector forces both a unique offset and agreement of its incident orbit variables. The resulting quotient is an ordinary counting CSP, with no weight change. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Cyclic
open Structure Plans Equalities

open scoped Classical
variable {S P I V A X : Type} {r : I → ℕ} (l : V → I) (f : (i : I) → Tensor S (r i))
variable [AddGroup P] (w : A × P ≃ Slots r l × P)

def Offsets := ∀ i t, (w (i,t)).2=(w (i,0)).2+t

def arg (u : A × P) := (w u).1
def origin (u : A × P) := (w (u.1,0)).1

theorem criterion (x : Slots r l → S) :
    Valid l w (stamp P x) ↔ Offsets l w ∧ ∀ u, x (arg l w u)=x (origin l w u) := by
  constructor
  · intro h
    exact ⟨fun i t => congrArg Prod.snd (h i t),
      fun u => congrArg Prod.fst (h u.1 u.2)⟩
  rintro ⟨t,u⟩ i z
  exact Prod.ext (u (i,z)) (t i z)

abbrev Variable := Class (arg l w) (origin l w)
def variableOf := cl (arg l w) (origin l w)

variable [Fintype V] [Fintype S]

def CSP [Fintype X] [DecidableEq X] (loc : Slots r l → X) :=
  ∑ z : X → S, data l f (z ∘ loc)

variable [Fintype P] [DecidableEq V] [DecidableEq P]

theorem conflict (h : ¬Offsets l w) : EO l f w=0 := by
  rw [impose]
  exact Finset.sum_eq_zero fun x _ => ite_eq_right (fun k => h ((criterion l w x).mp k).1)

theorem quotient [Fintype (Variable l w)] [DecidableEq (Variable l w)] (h : Offsets l w) :
    EO l f w=CSP l f (variableOf l w) := by
  rw [impose]
  symm
  apply Fintype.sum_of_injective _ (injective (arg l w) (origin l w))
  · intro x k
    rw [Equalities.image] at k
    exact ite_eq_right (fun t => k ((criterion l w x).mp t).2)
  intro z
  rw [ite_eq_left ((criterion l w _).mpr ⟨h,(Equalities.image _ _ _).mp ⟨z,rfl⟩⟩)]
  rfl

omit [Fintype S] [Fintype P] [DecidableEq V] [DecidableEq P] in
theorem size [Fintype (Variable l w)] :
    Fintype.card (Variable l w) ≤ Fintype.card (Slots r l) :=
  Fintype.card_le_of_surjective _ Quotient.mk_surjective

end Holant.Framework.Cyclic
