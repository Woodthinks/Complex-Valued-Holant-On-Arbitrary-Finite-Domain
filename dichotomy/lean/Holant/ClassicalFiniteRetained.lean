import Holant.ClassicalFiniteCharts
import Holant.ClassicalFiniteRegistered
import Holant.MachineFuseLeast
import Holant.ClassicalProbeModels

/-!
# Registered finite forms in a selected physical network

The local factor left after removing unregistered pure pairs has entries
in the fixed menu, up to a scalar, in the incident chart frames. The
same frame works for all compatible choices of the remaining sectors.
-/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace Holant.Pauli
namespace Sites.Selection

open Matrix Channel Gauge Cook.Directed Conditional Slot Change Assembly FiniteForm
open scoped Kronecker Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {W : N.Selection} {M : Menu}
  (A : W.Charts M) {f : ∀ v, Config (Local I B v) → ℂ}
  [∀ p, DecidableEq (B p)] [DecidableEq D] [Nonempty D] (H : Physical S)
  {Z : Set ℂ} {n : ℕ} (hf : N.Prepared f n Z) (v : V) (a : W.LabelsAt v)

abbrev packets (A : W.Charts M) : W.Registering := fun p => (A p).F

def retainedFrame (i : W.retainedAt f v a) : Rot (W.Row v a i.val) :=
  (A ⟨v,i.val.1⟩).U (a i.val.1) i.val.2
    ((W.keep_iff v a i.val).mp (W.contains f H hf.available v a i.property))

theorem finite_registered {c : ℂ} {hr : Ready (c • W.ketAt f v a)}
    (Q : hr.Family) {z : Config (W.Row v a)} (hz : (c • W.ketAt f v a) z ≠ 0) :
    let r := W.compatibleSet f v a hr
    ∃ (u : ℂ) (g : (∀ i : W.retainedAt f v a, W.Row v a i.val) → ℂ),
      u ≠ 0 ∧ FiniteForm.frame (retainedFrame A H hf v a) *ᵥ r.registered Q z = u • g ∧
        ∀ x, g x ∈ (FiniteForm.registered M n n).values := by
  let J := W.retainedAt f v a
  let F := packets A
  let R := siteBasis F H hf.available v a
  let _ : ∀ i : ↥J, AddCommGroup (Fin (R i).n) := fun i => (R i).group
  let r := W.compatibleSet f v a hr
  let b := fun i : ↥J => (A ⟨v,i.val.1⟩).c (a i.val.1) i.val.2
    ((W.keep_iff v a i.val).mp (W.contains f H hf.available v a i.property))
  have h (i : ↥J) : (R i).T.Located M (retainedFrame A H hf v a i) (b i) :=
    (A ⟨v,i.val.1⟩).found _ _ _
  have hd (i : ↥J) : Fintype.card (W.Row v a i.val) ≤ n :=
    ((W.item ⟨v,i.val.1⟩).L.slot_le (a i.val.1) i.val.2).trans (hf.width _)
  have hb : Fintype.card ↥J ≤ n := by
    refine (Fintype.card_le_of_injective (fun i : ↥J => i.val) Subtype.val_injective).trans ?_
    change Fintype.card (W.Positions v) ≤ n
    rw [Fintype.card_sigma]
    exact (Finset.sum_le_sum (fun i _ => (W.item ⟨v,i⟩).capacity)).trans (hf.slots v)
  have hn := r.norm Q hz
  have hx : r.registered Q z ≠ 0 := by
    intro u
    rw [u,dotProduct_zero] at hn
    exact zero_ne_one hn
  have hy : r.mass Q • star (r.registered Q z) ≠ 0 := by
    intro u
    rw [u,zero_dotProduct] at hn
    exact zero_ne_one hn
  exact registered_form (X := fun i : ↥J => W.Row v a i.val) (G := fun i => Fin (R i).n)
    (T := fun i => (R i).T) h hd hb hx hy
    (least_test F H hf.available v a Q hz)

end Sites.Selection

end Holant.Pauli

