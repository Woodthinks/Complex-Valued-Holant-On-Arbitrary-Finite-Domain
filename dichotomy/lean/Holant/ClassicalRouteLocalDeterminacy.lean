import Holant.ClassicalLiftVisit

/-! A formal continuation is fixed at a given input slot and sector.
The controlled visit compares a pure pair against the product branch
that would arise if a different supported tuple used another partner. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed Conditional Change Slot Route
open scoped Classical MatrixOrder ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ u, Config (Local I (fun _ => D) u) → ℂ}
  {u : V} {a b : W.LabelsAt u} {i j l : W.Positions u} {c d : ℂ}

omit [DecidableEq D] in
theorem firstSpace_rank (a : W.LabelsAt u) (i : W.Positions u) :
    (W.firstSpace u i a).rank = Fintype.card (W.Row u a i) ^ 2 := by
  unfold firstSpace Slot.Array.source Slot.Grid.matrixSector Slot.Hilbert.space
  rw [Matrix.rank_self_mul_conjTranspose, ← Matrix.rank_conjTranspose_mul_self,
    Slot.Hilbert.iso ((W.grids u i.1).position_iso i.2 (a i.1)),
    Matrix.rank_of_isUnit _ isUnit_one,Fintype.card_prod,pow_two]

theorem bond_same_sector (H : Pauli.Physical S) (hf : W.Flat f)
    (ha : Change.Ready (c • W.ketAt f u a)) (hb : Change.Ready (d • W.ketAt f u b))
    (he : a i.1 = b i.1) (h : ha.Bond i j) : hb.Bond i j := by
  by_contra hn
  have ne : i ≠ j := h.2.1.symm
  obtain ⟨M,hm⟩ := W.transition_step i j a hf ne ha
  obtain ⟨R,hr⟩ := W.transition_step i j b hf ne hb
  rw [propext (iff_true_intro h)] at hm
  rw [propext (iff_false_intro hn)] at hr
  obtain ⟨P,hP,hT⟩ := hm.pure trivial
  have eq : W.firstSpace u i a = W.firstSpace u i b := by
    change (W.grids u i.1).matrixSector i.2 (a i.1) =
      (W.grids u i.1).matrixSector i.2 (b i.1)
    rw [he]
  rw [← eq] at hr
  have hd : 1 < (W.firstSpace u i a).rank := by
    rw [firstSpace_rank,pow_two]
    exact h.1.trans_le (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  exact pure_excludes_product_left H (W.display_code u H) (W.visit_gate i j hf H ne)
    hm.start hr.finish hd hP hT (hr.product id)

theorem bond_formal_partner (H : Pauli.Physical S) (hf : W.Flat f)
    (ha : Change.Ready (c • W.ketAt f u a)) (hb : Change.Ready (d • W.ketAt f u b))
    (he : a i.1 = b i.1) (h : ha.Bond i j) (g : hb.Bond i l) : j = l :=
  (bond_same_sector H hf ha hb he h).unique g

end Holant.Pauli.Sites.Selection
