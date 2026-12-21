import Framework.OrbitBlocks

/-! The right vertices retain the argument order of the constraint list. An incidence bijection matches each left connector port to one right slot and one offset. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Cyclic
open Structure Plans

open scoped Classical
variable {S P I V A : Type} {r : I → ℕ} (l : V → I) (f : (i : I) → Tensor S (r i))
variable [Fintype V]

def data (x : Slots r l → S) : ℂ := ∏ v, f (l v) (fun i => x ⟨v,i⟩)

def right (y : Slots r l × P → S × P) : ℂ :=
  ∏ v, table (f (l v)) (fun i => y (⟨v,i.1⟩,i.2))

theorem forced {y : Slots r l × P → S × P} (k : right l f y≠0) :
    y ∈ Set.range (stamp P) := by
  have t (v : V) := supported (f (l v)) (fun i => y (⟨v,i.1⟩,i.2))
    (Finset.prod_ne_zero_iff.mp k v (Finset.mem_univ _))
  choose z hz using t
  refine ⟨fun i => z i.1 i.2,?_⟩
  funext u
  exact congrFun (hz u.1.1) (u.1.2,u.2)

variable [AddGroup P]

theorem value (x : Slots r l → S) : right l f (stamp P x)=data l f x := by
  apply Finset.prod_congr rfl
  intro v _
  exact stamped (f (l v)) (fun j => x ⟨v,j⟩)

variable (w : A × P ≃ Slots r l × P)

def Valid (y : Slots r l × P → S × P) := ∀ i, Connector (fun t => y (w (i,t)))

variable [Fintype P] [Fintype S] [DecidableEq V] [DecidableEq P]

def EO := ∑ y, if Valid l w y then right l f y else 0

theorem impose :
    EO l f w=∑ x : Slots r l → S, if Valid l w (stamp P x) then data l f x else 0 := by
  symm
  apply Fintype.sum_of_injective _ fixed
  · intro y k
    have h : right l f y=0 := Classical.byContradiction fun t => k (forced l f t)
    simp [h]
  intro x
  rw [value]

end Holant.Framework.Cyclic
