import Holant.ClassicalSites

/-!
# Closing a balanced product

An independent assignment is made to each incidence before identifying
opposite labels. A fixed orientation is only used to write one edge
delta per orbit. This convention treats loops exactly as distinct-site
edges.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed

namespace Sites

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {A : Bundle C} {S : Set (Gate A D)}
  [Fintype V] [DecidableEq V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  (N : Sites S I B)

abbrev Assignment (I : V → Type) (B : (Σ v, I v) → Type) := ∀ v i, B ⟨v,i⟩

def value [∀ p, DecidableEq (B p)] :=
  ∑ x : Assignment I B, if (∀ p, N.e p (x p.1 p.2) = x (N.σ p).1 (N.σ p).2)
    then ∏ v, N.ket v (x v) else 0

def source (p : Σ v, I v) : Prop :=
  Fintype.equivFin (Σ v, I v) p < Fintype.equivFin (Σ v, I v) (N.σ p)

instance (p : Σ v, I v) : Decidable (N.source p) := by unfold source; infer_instance

omit [DecidableEq V] in
theorem opposite (p : Σ v, I v) : N.source (N.σ p) ↔ ¬ N.source p := by
  unfold source
  rw [N.invol p,not_lt]
  exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h (fun he =>
    N.free p ((Fintype.equivFin _).injective he))⟩

abbrev Sources := {p : Σ v, I v // N.source p}

omit [Fintype V] [DecidableEq V] in
theorem flip_eq (x : Assignment I B) (p : Σ v, I v)
    (h : N.e (N.σ p) (x (N.σ p).1 (N.σ p).2) = x (N.σ (N.σ p)).1 (N.σ (N.σ p)).2) :
    N.e p (x p.1 p.2) = x (N.σ p).1 (N.σ p).2 := by
  apply (N.e (N.σ p)).injective
  rw [h]
  exact eq_of_heq ((N.cycle _ _).trans (by
    exact (show HEq (x (N.σ (N.σ p)).1 (N.σ (N.σ p)).2) (x p.1 p.2) from
      (by rw [N.invol p])).symm))

variable [∀ p, DecidableEq (B p)]

def delta (t : N.Sources) (u : B t.val) (v : B (N.σ t.val)) : ℂ :=
  if N.e t.val u = v then 1 else 0

def row (x : Assignment I B) (p : Σ v, I v) := x p.1 p.2

omit [DecidableEq V] in
theorem deltas (x : Assignment I B) :
    (∏ t : N.Sources, N.delta t (row x t.val) (row x (N.σ t.val))) =
      if (∀ p, N.e p (x p.1 p.2) = x (N.σ p).1 (N.σ p).2) then 1 else 0 := by
  split
  next he =>
    exact Finset.prod_eq_one fun t _ => ite_eq_left (he t.val)
  next he =>
    push Not at he
    obtain ⟨p,hp⟩ := he
    by_cases hs : N.source p
    · exact Finset.prod_eq_zero (Finset.mem_univ (⟨p,hs⟩ : N.Sources)) (ite_eq_right hp)
    have h' := (N.opposite p).mpr hs
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨N.σ p,h'⟩ : N.Sources))
      (ite_eq_right (mt (N.flip_eq x p) hp))

theorem value_eq :
    N.value = ∑ x : Assignment I B, (∏ v, N.ket v (x v)) *
      ∏ t : N.Sources, N.delta t (row x t.val) (row x (N.σ t.val)) := by
  apply Finset.sum_congr rfl
  intro x _
  rw [N.deltas x]
  split <;> simp

end Sites

end Holant.Pauli

