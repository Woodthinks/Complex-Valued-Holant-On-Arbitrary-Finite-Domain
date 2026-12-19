import Holant.MachineFuseSpectator
import Holant.ClassicalSpreadRead

/-!
# Changing the ambient placement of a registered position

The local embedding is a tensor product with the selected spectator
support. Taking a trace removes that support. In the reverse direction
the recorded local tuple supplies a fresh copy of the spectator.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Pauli
open Matrix Channel Mixing Physical Cook.Directed Conditional Slot
open scoped Kronecker ComplexOrder
namespace History
variable {C D X Y A : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)} {h : History S} {P : Placement C D X}
  {Q : Placement C D Y} [Fintype X] [Fintype A] [DecidableEq A] [Nonempty A]
  {U : Matrix X A ℂ} {R : Op Y}

theorem Has.restored (hu : Uᴴ * U = 1)
    (hp : h.Has (P.pair Q) ((U * Uᴴ) ⊗ₖ R)) :
    h.Has Q R := by
  have he : ((U * Uᴴ) ⊗ₖ R).submatrix (Equiv.prodComm Y X) (Equiv.prodComm Y X) =
      R ⊗ₖ (U * Uᴴ) := by
    ext ⟨x,y⟩ ⟨z,w⟩
    exact mul_comm _ _
  have hl := (hp.move (swap Q P)).left
  rw [he,left_tensor,Matrix.trace_mul_comm,hu,Matrix.trace_one] at hl
  have hq := hl.smul (Fintype.card A : ℂ)⁻¹
  rw [inv_smul_smul₀ Splitting.card_ne] at hq
  exact hq

end History

namespace Slot.Array
open Change Assembly
variable {C D T : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} {h k : History S}
  [Fintype T] [DecidableEq T] {B J : T → Type}
  [∀ t, Fintype (B t)] [∀ t, Nonempty (B t)] [∀ t, DecidableEq (B t)]
  {P : ∀ t, Placement C D (B t)}
  {E : ∀ t, J t → Op (B t)} (L : ∀ t, Grid (E t))
  (a : Config J) (t : T) (i : (L t).I)

omit [Fintype C] [DecidableEq C] [Fintype D] [∀ t, Fintype (B t)] [∀ t, DecidableEq (B t)] in
theorem decompose : Placement.Order (arena P) ((P t).pair (space P (Other t))) (readOne B t) :=
  (single P t).split_order (view P _)

omit [∀ t, DecidableEq (B t)] in
theorem release {K : Type} [Fintype K] (M : K → Op ((L t).T (a t) i))
    (hg : h.Copies (arena P) (fun z =>
      action (Slot.chart (chart L a) (⟨t,i⟩ : Positions L)) (M z))) :
    h.Copies (P t) (fun z => action (Slot.chart ((L t).V (a t)) i) (M z)) := by
  have hr := hg.reorder (decompose (P := P) t).inverse
  simp only [split_element,Matrix.submatrix_submatrix,Equiv.self_comp_symm,
    Matrix.submatrix_id_id] at hr
  apply History.Copies.shrink (R := otherMap L a t * (otherMap L a t)ᴴ) _ hr
  intro he
  have hi := congrArg Matrix.trace he
  rw [Matrix.trace_mul_comm,other_iso,Matrix.trace_one,Matrix.trace_zero] at hi
  exact Splitting.card_ne hi



omit [∀ t, DecidableEq (B t)] in
include i in
theorem extra (he : k.Has (arena P) (family E a)) :
    k.Has (space P (Other t)) (otherMap L a t * (otherMap L a t)ᴴ) := by
  have hs := split_element L a t i 1
  rw [action_one,action_one,Slot.chart_support,Slot.chart_support,(L t).supp] at hs
  have hf : chart L a * (chart L a)ᴴ = family E a := (grid L).supp a
  rw [hf] at hs
  rw [hs] at he
  have ht := he.move (decompose (P := P) t).inverse
  rw [Matrix.submatrix_submatrix,Equiv.self_comp_symm,Matrix.submatrix_id_id,← (L t).supp] at ht
  exact ht.restored ((L t).iso (a t))

variable [DecidableEq D] [Nonempty D]

theorem extend (H : Physical S) (he : k.Has (arena P) (family E a))
    {K : Type} [Fintype K] (M : K → Op ((L t).T (a t) i))
    (hg : h.Copies (P t) (fun z => action (Slot.chart ((L t).V (a t)) i) (M z))) :
    (h.join k).Copies (arena P) (fun z =>
      action (Slot.chart (chart L a) (⟨t,i⟩ : Positions L)) (M z)) := by
  simp only [split_element]
  exact (hg.restore H (extra L a t i he)).reorder (decompose (P := P) t)

end Slot.Array
end Holant.Pauli
