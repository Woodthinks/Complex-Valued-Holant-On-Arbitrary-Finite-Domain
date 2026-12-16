import Holant.MachineReturn
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-! A coloring of the retained slots together with one free choice per
empty cycle is exactly a coloring satisfying all inserted identities. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Orbit
open scoped Classical

variable {D : Type} {n : ℕ} (π : Equiv.Perm (Fin n)) (p : Fin n → Bool)

theorem is_free {i : Fin n} (e : p (root π p i) ≠ true) : bare π p (root π p i) := by
  unfold root at e ⊢
  split
  · rename_i u
    exact False.elim (e (by rw [ite_eq_left u]; exact u))
  · exact bare_least _ _ (by assumption)

def place (i : Fin n) : Kept p ⊕ Free π p :=
  if e : p (root π p i) = true then .inl ⟨_,e⟩ else .inr ⟨_,is_free _ _ e⟩

theorem place_step {i : Fin n} (h : p i = false) : place π p (π i) = place π p i := by
  have e := root_step π p h
  unfold place
  split <;> split
  · exact congrArg Sum.inl (Subtype.ext e)
  · rename_i u v
    exact False.elim (v (e ▸ u))
  · rename_i u v
    exact False.elim (u (e.symm ▸ v))
  · exact congrArg Sum.inr (Subtype.ext e)

theorem place_kept (i : Kept p) : place π p i.val = .inl i := by
  unfold place
  rw [dite_eq_left (by rw [root_active π p i.property]; exact i.property)]
  exact congrArg Sum.inl (Subtype.ext (root_active π p i.property))

theorem place_free (i : Free π p) : place π p i.val = .inr i := by
  unfold place
  rw [dite_eq_right (by rw [root_bare π p i.property,(i.property _ (start _ _)).1]; decide)]
  exact congrArg Sum.inr (Subtype.ext (root_bare π p i.property))

theorem place_next (i : Kept p) : place π p (π i.val) = .inl (induced π p i) := by
  unfold place
  have e := root_step_active π p i
  rw [dite_eq_left (by rw [e]; exact (step π p i).property)]
  exact congrArg Sum.inl (Subtype.ext e)

abbrev Data (D : Type) := (Kept p → D) × (Free π p → D)
def color (u : Data π p D) (i : Fin n) := Sum.elim u.1 u.2 (place π p i)

theorem color_injective : Function.Injective (color (D := D) π p) := by
  intro u v h
  apply Prod.ext
  · funext i
    simpa [color,place_kept] using congrFun h i.val
  · funext i
    simpa [color,place_free] using congrFun h i.val

theorem completion (x : Fin n → D) (hx : ∀ i, p i = false → x (π i) = x i) :
    ∃ u, color π p u = x := by
  refine ⟨(fun i => x i.val,fun i => x i.val),?_⟩
  funext i
  unfold color place
  split <;> exact consistent π p x hx i

def size := Fintype.card (Kept p)

def rank (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j => p j = true ∧ j.val < i.val)).card

theorem rank_lt (i : Kept p) : rank p i.val < size p := by
  unfold rank size Kept
  rw [Fintype.card_subtype]
  apply Finset.card_lt_card
  constructor
  · intro k h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k,(Finset.mem_filter.mp h).2.1⟩
  · intro h
    have e := h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.property⟩)
    exact (lt_irrefl _) (Finset.mem_filter.mp e).2.2

theorem strict {i j : Kept p} (e : i.val < j.val) : rank p i.val < rank p j.val := by
  apply Finset.card_lt_card
  constructor
  · intro k h
    obtain ⟨h₁,h₂,h₃⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨h₁,h₂,h₃.trans e⟩
  · intro h
    have d := h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.property,e⟩)
    exact (lt_irrefl _) (Finset.mem_filter.mp d).2.2

def index : Kept p ≃ Fin (size p) := by
  refine Equiv.ofBijective (fun i => ⟨rank p i.val,rank_lt p i⟩) ?_
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by rw [Fintype.card_fin]; rfl⟩
  intro i j h
  have q : rank p i.val = rank p j.val := congrArg Fin.val h
  rcases lt_trichotomy i.val j.val with e|e|e
  · exact False.elim ((strict p e).ne q)
  · exact Subtype.ext e
  · exact False.elim ((strict p e).ne q.symm)

def compressed := ((index p).symm.trans (induced π p)).trans (index p)

theorem compressed_val (i : Fin (size p)) :
    (compressed π p i).val = rank p (settle π p (π ((index p).symm i).val)) := rfl

end Holant.Oracle.Orbit
