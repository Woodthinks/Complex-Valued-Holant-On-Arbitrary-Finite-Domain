import Framework.OccurrenceCycles

/-! Send offset zero along each occurrence cycle. Every other offset stays at its current block. The connector condition is precisely invariance of the states under the cycle. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Cyclic
open Plans Structure

variable {S I X V : Type} {r : I → ℕ} (l : V → I) [Fintype V] [DecidableEq X]
variable (u : Slots r l → X) (P : Type) [AddGroup P] [DecidableEq P]

def turn (t : P) : Equiv.Perm (Slots r l) := if t=0 then cycle u else Equiv.refl _

def pairing : Slots r l × P ≃ Slots r l × P where
  toFun i := (turn l u P i.2 i.1,i.2)
  invFun i := ((turn l u P i.2).symm i.1,i.2)
  left_inv := by intro; simp
  right_inv := by intro; simp

theorem offsets : Offsets l (pairing l u P) := fun _ _ => (zero_add _).symm

theorem success [Nontrivial P] (x : Slots r l → S) :
    Valid l (pairing l u P) (stamp P x) ↔ ∀ i, x (cycle u i)=x i := by
  rw [criterion]
  have t (i z) : arg l (pairing l u P) (i,z)=turn l u P z i := rfl
  have j (i z) : origin l (pairing l u P) (i,z)=cycle u i := by
    change turn l u P 0 i=cycle u i
    simp [turn]
  constructor
  · obtain ⟨z,g⟩ := exists_ne (0:P)
    intro a i
    have v := (a.2 (i,z)).symm
    simpa [j,t,turn,g] using v
  intro a
  refine ⟨offsets _ _ _,?_⟩
  rintro ⟨i,z⟩
  rw [j,t]
  by_cases b : z=0 <;> simp [turn,b,a]

open scoped Classical in
theorem reduction [Nontrivial P] [Fintype P] [Fintype S] [DecidableEq V]
    (f : (i : I) → Tensor S (r i)) :
    EO l f (pairing l u P)=∑ x : Slots r l → S, if ∀ i, x (cycle u i)=x i then data l f x else 0 := by
  classical
  rw [impose]
  exact Finset.sum_congr rfl (fun x _ => if_congr (success l u P x) rfl rfl)

end Holant.Framework.Cyclic
