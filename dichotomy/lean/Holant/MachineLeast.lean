import Holant.MachineRoute

/-! Locating the least name of a cycle by the minimality and
reachability tests. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Tour
open Orbit

theorem least_eq_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    j = least π i ↔ j ∈ cycle π i ∧ first π j = true := by
  have h : least π i ∈ cycle π i := Finset.min'_mem _ ⟨_,start _ _⟩
  constructor
  · rintro rfl
    refine ⟨h,(first_iff _ _).mpr ?_⟩
    rw [equal_cycles π h]
    exact fun _ t => Finset.min'_le _ _ t
  · rintro ⟨t,e⟩
    have p := (first_iff _ _).mp e
    rw [equal_cycles π t] at p
    exact le_antisymm (p _ h) (Finset.min'_le _ _ t)

variable {X : Type} {n : X → ℕ} {enc : X → Word} {π : ∀ x, Equiv.Perm (Fin (n x))}

theorem Indexed.minimum (g : Indexed enc π) {i : ∀ x, Fin (n x)}
    (hi : Counts enc (fun x => (i x).val)) :
    Counts enc (fun x => (least (π x) (i x)).val) := by
  let e := Index.ordinal n
  have t := (g.read Sigma.fst e.origin).reachable (i := fun y => i y.1) (j := fun y => y.2)
    (hi.atBase n) (Unary.index _ _)
  exact e.determine (v := fun x => least (π x) (i x)) g.length
    ((t.and (g.roots.map (· = true))).iff (fun _ => (least_eq_iff _ _ _).symm))

end Holant.Oracle.Tour
