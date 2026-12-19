import Holant.MachineFiniteShape

/-!
# Polynomial-time rows of varying finite ordinals

The external code is an index of the whole row. Individual
coordinates can also be requested by a separate computation.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
variable {X Y : Type} {enc : X → Word} {code : Y → Word}
  {n : X → ℕ} {m : ∀ x, Fin (n x) → ℕ}
  {A : ∀ x, Fin (n x) → Type} {r d : ℕ}

def Positions (enc : X → Word)
    (a : ∀ x i, A x i ≃ Fin (m x i)) (v : ∀ x i, A x i) :=
  ∀ ⦃Y : Type⦄ ⦃code : Y → Word⦄ (t : Y → X) (j : ∀ y, Fin (n (t y))),
    Computes code (fun y => enc (t y)) → Counts code (fun y => (j y).val) →
    Counts code (fun y => (a (t y) (j y) (v (t y) (j y))).val)

variable {a : ∀ x i, A x i ≃ Fin (m x i)} {v : ∀ x i, A x i}

theorem Positions.read (h : Positions enc a v) (t : Y → X)
    (ht : Computes code (fun y => enc (t y))) :
    Positions code (fun y => a (t y)) (fun y => v (t y)) := by
  intro Z src s j hs hj
  exact h (t ∘ s) j (ht.read s hs) hj

namespace ShapeRead

abbrev Words (s : Sizes) := ∀ i, Fin (s.2 i)

def cells (a : ∀ x i, A x i ≃ Fin (m x i)) :
    Index (fun x => ∀ i, A x i) where
  length x := Fintype.card (Words ⟨n x,m x⟩)
  slot x := (Equiv.piCongrRight (a x)).trans (Fintype.equivFin (Words ⟨n x,m x⟩))

variable (h : ShapeRead enc r d m)
include h

theorem clock (a : ∀ x i, A x i ≃ Fin (m x i)) :
    (cells a).Clock false (fun _ => True) enc :=
  h.visible.number (fun s => Fintype.card (Words s))

def recover (s : Sizes) (x j : ℕ) : ℕ :=
  if hx : x < Fintype.card (Words s) then
    if hj : j < s.1 then
      ((Fintype.equivFin (Words s)).symm ⟨x,hx⟩ ⟨j,hj⟩).val
    else 0
  else 0

omit h in
theorem recover_val (s : Sizes) (v : Words s) (j : Fin s.1) :
    recover s ((Fintype.equivFin (Words s)) v).val j.val = (v j).val := by
  simp only [recover,dite_eq_left (Fin.isLt _)]
  exact congrArg (fun u : Words s => (u j).val) ((Fintype.equivFin (Words s)).symm_apply_apply v)

theorem limited (a : ∀ x i, A x i ≃ Fin (m x i)) (x : X) :
    (cells a).length x ≤ (d+1) ^ r := by
  change Fintype.card (∀ i, Fin (m x i)) ≤ _
  rw [Fintype.card_pi]
  refine le_trans (b := ∏ _ : Fin (n x), (d+1)) ?_ ?_
  · exact Finset.prod_le_prod fun i _ => by
      rw [Fintype.card_fin]
      exact (h.bound x i).trans (Nat.le_succ _)
  · simpa using Nat.pow_le_pow_right (Nat.succ_pos d) (h.short x)

theorem expose (g : (cells a).Item false (fun _ => True) enc v) :
    Positions enc a v := by
  intro Z src t j ht hj
  have hs := h.read t ht
  have hu := (g.ordinal.read t ht).limited (fun z => le_trans
    ((cells a).slot _ (v (t z))).isLt.le (h.limited a _))
  have hi := hj.limited (a := r) fun z => (j z).isLt.le.trans (hs.short z)
  apply (((hs.visible.map₂ hu recover).map₂ hi (fun w i => w i)).number id).congr
  intro z
  apply congrArg Encoding.unary
  change recover ⟨n (t z), m (t z)⟩ ((cells a).slot (t z) (v (t z))).val (j z).val = _
  exact recover_val ⟨n (t z),m (t z)⟩ (fun i => a (t z) i (v (t z) i)) (j z)

end ShapeRead
end Holant.Oracle
