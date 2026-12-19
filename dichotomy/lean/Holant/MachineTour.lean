import Holant.MachineOrbitIndex
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Polynomially indexed cycles of a permutation

Choose the least label in each cycle. Flattening its orbit gives
a bijection from the list of cycle positions onto the original wires.
The successor of a position is transported by the permutation itself.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Tour
open Function Orbit

variable {n : ℕ} (π : Equiv.Perm (Fin n))
def first (i : Fin n) := decide (∀ j : Fin n, i ≤ (⇑π)^[j.val] i)
abbrev count := size (first π)
def seed (j : Fin (count π)) : Fin n := ((index (first π)).symm j).val

theorem seed_injective : Injective (seed π) :=
  Subtype.val_injective.comp (index _).symm.injective

theorem first_iff (i : Fin n) : first π i = true ↔ ∀ j ∈ cycle π i, i ≤ j := by
  simp [first,cycle]

theorem seed_le (j : Fin (count π)) : ∀ i ∈ cycle π (seed π j), seed π j ≤ i :=
  (first_iff π _).mp ((index _).symm j).property

theorem exists_seed (i : Fin n) : ∃ j, i ∈ cycle π (seed π j) := by
  let a := least π i
  have e : cycle π a = cycle π i := equal_cycles π (Finset.min'_mem _ _)
  have h : first π a = true := (first_iff π a).mpr (fun j hj =>
    Finset.min'_le _ _ (e ▸ hj))
  refine ⟨index (first π) ⟨a,h⟩,?_⟩
  rw [seed,Equiv.symm_apply_apply]
  exact e.symm ▸ start π i

theorem period_pos (i : Fin n) : 0 < minimalPeriod π i := by
  obtain ⟨k,h⟩ := back π i
  exact IsPeriodicPt.minimalPeriod_pos (n := k+1) (Nat.succ_pos _) h

theorem cycle_card (i : Fin n) : (cycle π i).card = minimalPeriod π i := by
  let u : Fin (minimalPeriod π i) → Fin n := fun k => (⇑π)^[k.val] i
  have inj : Injective u := fun x y h =>
    Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod x.isLt y.isLt).mp h)
  have eq : cycle π i = Finset.univ.image u := by
    ext x
    constructor
    · intro h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr
        ⟨⟨_,Nat.mod_lt j.val (period_pos π i)⟩,Finset.mem_univ _,iterate_mod_minimalPeriod_eq⟩
    · intro h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact mem_cycle π i j.val
  rw [eq,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

def steps (j : Fin (count π)) := minimalPeriod π (seed π j) - 1

theorem size_eq (j : Fin (count π)) : steps π j + 1 = minimalPeriod π (seed π j) :=
  Nat.sub_add_cancel (period_pos π _)

abbrev Points := Σ j : Fin (count π), Fin (steps π j+1)
def loc (v : Points π) := (⇑π)^[v.2.val] (seed π v.1)

theorem loc_injective : Injective (loc π) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  change (⇑π)^[j.val] (seed π i) = (⇑π)^[l.val] (seed π k) at h
  have a := equal_cycles π (mem_cycle π (seed π i) j.val)
  rw [h,equal_cycles π (mem_cycle π (seed π k) l.val)] at a
  have t := seed_injective π (le_antisymm
    (seed_le π i _ (by rw [← a]; exact start π _))
    (seed_le π k _ (by rw [a]; exact start π _)))
  subst k
  have p : j = l := Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
    (by rw [← size_eq]; exact j.isLt) (by rw [← size_eq]; exact l.isLt)).mp h)
  rw [p]

theorem loc_surjective : Surjective (loc π) := by
  intro i
  obtain ⟨j,h⟩ := exists_seed π i
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
  refine ⟨⟨j,⟨k.val % minimalPeriod π (seed π j),?_⟩⟩,iterate_mod_minimalPeriod_eq⟩
  rw [size_eq]
  exact Nat.mod_lt _ (period_pos π _)

def flatten : Points π ≃ Fin n := Equiv.ofBijective _ ⟨loc_injective π,loc_surjective π⟩

theorem next (i : Fin (count π)) (j : Fin (steps π i+1)) :
    flatten π ⟨i,finRotate _ j⟩ = π (flatten π ⟨i,j⟩) := by
  change (⇑π)^[(finRotate _ j).val] (seed π i) = π ((⇑π)^[j.val] (seed π i))
  rw [← iterate_succ_apply' π]
  obtain ⟨j,hj⟩ := j
  by_cases h : j < steps π i
  · rw [finRotate_of_lt h]
  · have e : j = steps π i := by omega
    subst j
    rw [finRotate_last']
    simp [size_eq]

end Holant.Oracle.Tour
