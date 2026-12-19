import Holant.CartanEdge

/-!
# Fixed coordinates for the two ends of an occupied wire

The length of the occupied frame is at most the ambient alphabet size.
Both orientations use the same initial coordinates, even when their
frame vectors are complex. Padding is valid over any scalar system with zero.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Holant.Pauli.Sites

open Matrix Cook.Directed Change
open scoped Classical

variable {C X W D : Type} [Fintype C] [DecidableEq C] [Fintype X]
  {A : Cook.Directed.Bundle C} {S : Set (Gate A X)}
  [Fintype W] {I : W → Type} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  [Fintype D] [Nonempty D] (N : Sites S I (fun _ => D))

theorem kept_le (p : Σ u, I u) : (N.oriented p).n ≤ Fintype.card D :=
  (N.oriented p).dim ▸ (N.rho p).rank_le_card_width

def code (p : Σ u, I u) : N.Kept p ↪ D :=
  (Fin.castLEEmb (N.kept_le p)).trans (Fintype.equivFin D).symm.toEmbedding

theorem code_number (p : Σ u, I u) (x : N.Kept p) :
    (Fintype.equivFin D (N.code p x)).val = x.val :=
  congrArg Fin.val ((Fintype.equivFin D).apply_symm_apply _)

theorem code_oriented (t : N.Sources) (x : N.Kept t.val) :
    N.code (N.σ t.val) (N.orientedEquiv t x) = N.code t.val x := by
  apply (Fintype.equivFin D).injective
  exact Fin.ext (by rw [N.code_number,N.code_number,N.oriented_number])

def codeWord (u : W) : Config (Local I N.Kept u) ↪ (I u → D) where
  toFun x i := N.code ⟨u,i⟩ (x i)
  inj' _ _ h := funext fun i => (N.code ⟨u,i⟩).injective (congrFun h i)

variable {K : Type} [Zero K] (f : ∀ u, Config (Local I N.Kept u) → K)

/-- Fill unused coordinates with zero. -/
def pad (u : W) (t : I u → D) : K :=
  if h : ∃ x, N.codeWord u x = t then f u h.choose else 0

theorem pad_apply (u : W) (x : Config (Local I N.Kept u)) :
    N.pad f u (N.codeWord u x) = f u x := by
  have h : ∃ y, N.codeWord u y = N.codeWord u x := ⟨x,rfl⟩
  rw [pad,dite_eq_left h]
  exact congrArg (f u) ((N.codeWord u).injective h.choose_spec)

theorem pad_ne {u : W} {t : I u → D} (h : N.pad f u t ≠ 0) :
    ∃ x, N.codeWord u x = t ∧ f u x ≠ 0 := by
  by_cases he : ∃ x, N.codeWord u x = t
  · obtain ⟨x,rfl⟩ := he
    exact ⟨x,rfl,(N.pad_apply f _ _).symm ▸ h⟩
  exact False.elim (h (by rw [pad,dite_eq_right he]))

end Holant.Pauli.Sites