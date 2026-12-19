import Holant.ClassicalGridSplit

/-!
# Terminal shared algebras at every certified cut

An available matched splitter confined to a minimal grid has scalar
or full action on each current slot. Different labels are allowed
to take different alternatives.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot.Grid

open MatchedSpace

variable {X J Y : Type} [Fintype X] [Fintype J] [Fintype Y] {E : J → Op X}
  {testGate : Op (X × X) → Prop} {L : Grid E} (i : L.I)
  (M : Blocks X Y) (e : Fin M.n ≃ J)

def position (L : Grid E) (i : L.I) (j : J) := chart (L.V j) i

def splitter (S : ∀ j, Split (L.position i j) M (e.symm j)) : Cut L i where
  A j := M.A (e.symm j)
  B j := Fin (S j).n
  na j := amplitude_nonempty (M.eta (e.symm j))
  nb j := ⟨⟨0,(S j).positive⟩⟩
  W j := (S j).V
  iso j := (S j).iso
  onto j := (S j).onto

theorem split_gate (S : ∀ j, Split (L.position i j) M (e.symm j)) :
    (splitter i M e S).nextGrid.gate {none} = Center.exchangeGate M := by
  unfold Center.exchangeGate
  rw [← e.symm.sum_comp (Center.partialSwap M),gate]
  refine Finset.sum_congr rfl fun j _ => ?_
  change exchange (Slot.replace (L.V j) i (S j).V) {none} = _
  rw [Slot.first]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  exact congrArg₂ (fun P Q : Op X => P ⊗ₖ Q) ((S j).unit a d) ((S j).unit d a)

theorem terminal (h : L.Minimal testGate) (ht : Test E testGate)
    (hg : testGate (Center.exchangeGate M))
    (he : ∀ k, E (e k) = block M k)
    (hs : ∀ j, Center.sector M (e.symm j) ≤ LinearMap.range (action (L.position i j))) :
    ∃ S : ∀ j, Split (L.position i j) M (e.symm j), ∀ j,
      Subsingleton (M.A (e.symm j)) ∨ Subsingleton (Fin (S j).n) := by
  have hh (j : J) : Nonempty (Split (L.position i j) M (e.symm j)) := by
    apply Slot.split M _ (chart_iso (L.iso j) i) _ (hs j)
    rw [chart_support,L.supp,← he,Equiv.apply_symm_apply]
  let S := fun j => Classical.choice (hh j)
  refine ⟨S,fun j => (splitter i M e S).trivial h ht ?_ j⟩
  rw [split_gate]
  exact hg

end Slot.Grid

end Holant.Pauli

