import Holant.MachineOriented

/-!
# Choosing a candidate orientation before examining the assignment

The canonical first position of a paired cycle is the false end
of the least numbered edge. This description uses only the formal
positions. It avoids any need to recognize a direction from the
coefficient matrices of a particular assignment.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Tour.Pairing
open Function Orbit

variable {n : ℕ} (P : Pairing n)

def Minimum (s : End n) : Prop := ∀ k : ℕ, s.1 ≤ ((⇑P.advance)^[k] s).1

theorem lead_iter (s : Fin n) (k : ℕ) :
    P.lead ((⇑P.cycleMap)^[k] s) = (⇑P.advance)^[k] (P.lead s) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply',iterate_succ_apply' P.advance,P.lead_next,ih]

theorem reverse_min {s : End n} (h : P.Minimum s) : P.Minimum (flip s) := by
  intro k
  let y := (⇑P.advance)^[k] (flip s)
  have e : cycle P.circuit (code y) = cycle P.circuit (code (flip s)) := by
    unfold y
    rw [← P.follow]
    exact equal_cycles _ (mem_cycle _ _ _)
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (e.symm ▸ start P.circuit (code (flip s)) :
    code (flip s) ∈ cycle P.circuit (code y))
  rw [P.follow] at hj
  have p := P.forward y j.val
  rw [code.injective hj,flip_flip] at p
  have q := h j.val
  rw [p] at q
  exact q

theorem root_bound {s : End n} (h : P.Minimum s) :
    code (s.1,false) ≤ P.root s := by
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp
    (show P.root s ∈ cycle P.circuit (code s) from Finset.min'_mem _ ⟨_,start _ _⟩)
  rw [P.follow] at e
  rw [← e]
  have q := h i.val
  change 0 + 2 * s.1.val ≤ (Diagram.loopNo ((⇑P.advance)^[i.val] s).2).val + 2 * ((⇑P.advance)^[i.val] s).1.val
  omega

theorem seed_min (j : Fin (count P.cycleMap)) :
    P.Minimum (P.lead (seed P.cycleMap j)) := by
  intro k
  rw [← P.lead_iter,lead_fst,lead_fst]
  exact seed_le P.cycleMap j _ (mem_cycle _ _ k)

theorem seed_false (j : Fin (count P.cycleMap)) :
    P.lead (seed P.cycleMap j) = (seed P.cycleMap j,false) := by
  let i := seed P.cycleMap j
  have m := P.seed_min j
  have h := P.leads i
  change P.Minimum (P.lead i) at m
  change P.lead i = (i,false)
  have t : P.root (flip (P.lead i)) ≤ code (flip (P.lead i)) :=
    Finset.min'_le _ _ (start _ _)
  change P.root (P.lead i) < P.root (flip (P.lead i)) at h
  have g := lt_of_le_of_lt (P.root_bound m) (lt_of_lt_of_le h t)
  by_cases a : P.chosen (i,false)
  · exact ite_eq_left a
  · simp only [lead,a,ite_false] at g
    exact False.elim (lt_irrefl _ g)

theorem seed_of_min (i : Fin n) (h : P.Minimum (i,false)) :
    ∃ j, seed P.cycleMap j = i := by
  have m : P.Minimum (P.lead i) := by
    unfold lead
    split
    · exact h
    · exact P.reverse_min h
  have t : first P.cycleMap i = true := by
    apply (first_iff _ _).mpr
    intro q hq
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    have a := m j.val
    rw [← P.lead_iter,lead_fst,lead_fst] at a
    exact a
  use index (first P.cycleMap) ⟨i,t⟩
  rw [seed,Equiv.symm_apply_apply]

end Holant.Oracle.Tour.Pairing
