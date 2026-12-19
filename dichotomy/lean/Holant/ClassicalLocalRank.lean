import Holant.ClassicalBranchRank

/-!
# Full active marginals on the actual incidence grid

The labels used in the physical contraction give complete support on
each nonzero local component. This proof uses the entire local grid of
choices, independently of the count of compatible global assignments.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Sites

open Conditional Change

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {A : Cook.Directed.Bundle C} {S : Set (Gate A D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  (N : Sites S I B)

abbrev Selected (v : V) (a : N.LabelsAt v) (i : I v) := N.Slot ⟨v,i⟩ (a i)

instance slot_nonempty (v : V) (a : N.LabelsAt v) (i : I v) : Nonempty (N.Selected v a i) :=
  ⟨⟨0,(N.labels ⟨v,i⟩).reg.frame.live (a i)⟩⟩

def chosen (v : V) (a : N.LabelsAt v) (i : I v) :
    Matrix (B ⟨v,i⟩) (N.Selected v a i) ℂ := (N.labels ⟨v,i⟩).reg.frame.inc (a i)

def panels (v : V) (i : I v) := (N.labels ⟨v,i⟩).reg.E

theorem finest (v : V) (i : I v) :
    Finest S (N.P v i) (N.active ⟨v,i⟩) (N.panels v i) :=
  (N.labels ⟨v,i⟩).fixed ▸ (N.labels ⟨v,i⟩).reg.finest

theorem table (v : V) (a : N.LabelsAt v) :
    N.localComponent v a = (kron (X := Local I B v) (Y := N.Selected v a)
      (N.chosen v a))ᴴ *ᵥ N.ket v := rfl

theorem chosen_iso (v : V) (a : N.LabelsAt v) (i : I v) :
    (N.chosen v a i)ᴴ * N.chosen v a i = 1 := (N.labels ⟨v,i⟩).reg.frame.iso _

theorem chosen_proj (v : V) (a : N.LabelsAt v) (i : I v) :
    N.chosen v a i * (N.chosen v a i)ᴴ = N.panels v i (a i) :=
  (N.labels ⟨v,i⟩).reg.frame.proj _

variable [DecidableEq D] [Nonempty D] [∀ p, DecidableEq (B p)]

theorem local_full (H : Physical S) (v : V) (a : N.LabelsAt v)
    (hn : N.localComponent v a ≠ 0) (i : I v) :
    (reduced (N.localComponent v a) (Change.Bundle.one (N.Selected v a) i)).PosDef :=
  branch_rank (f := N.ket v) (P := N.P v) (B := Local I B v) (K := N.Selected v a)
    (J := Local I N.Block v) (W := fun i => N.active ⟨v,i⟩) (E := N.panels v)
    H (N.available v) (N.finest v) (fun j => N.supports_rho ⟨v,j⟩) a (N.chosen v a)
    (N.chosen_iso v a) (N.chosen_proj v a) hn i

end Sites

end Holant.Pauli

