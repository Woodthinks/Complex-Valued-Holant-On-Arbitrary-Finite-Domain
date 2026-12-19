import Holant.ChannelFlagSlotLabels
import Holant.ClassicalToralFits
import Holant.MachineFuseUniform

/-! Normalized passages at arbitrary gauge-equivalent vertex data. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open Matrix Finset Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Channel.Filtration.Controlled
open scoped Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}
  {p : Σ v, I v}

open Channel.Filtration Channel.Filtration.ReplayOp
open Holant.Pauli.Torus
variable [DecidableEq D] {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
    {pin : (Σ s,I s) ≃ C × Bool}

variable (f : Channel.Filtration.Physical.Input ℂ D I)


def Normalized (W : N.Selection) (f : Channel.Filtration.Physical.Input ℂ D I) (A : W.Diagonal r) (F : W.Slots) : Prop :=
  ∀ (x y : W.Point) (M : Matrix (SpaceAt x) (SpaceAt y) ℂ),
    W.Passage f x y M →
    Slot.Toral.Matches (tag A x) (tag A y) ((chosen F x).val * M * (chosen F y).valᵀ) ∧
    Slot.Toral.Proportional ((chosen F x).val * M * (chosen F y).valᵀ)

variable {f} (H : Holant.Pauli.Physical S) (avail : ∀ v,Available (N.P v) S (f v))

include H avail in
theorem retained_constant (A : W.Diagonal r) (v : V) (a : W.LabelsAt v)
    (i : W.Positions v) (hi : i ∈ W.retainedAt f v a)
    (x y : W.Row v a i) : tag A (W.point v a i) x = tag A (W.point v a i) y :=
  (A ⟨v,i.1⟩).constant_mark (a i.1) i.2 H
    ((W.keep_iff v a i).mp (W.contains f H avail v a hi)) x y

include H avail in
theorem free_constant (A : W.Diagonal r) (v : V) (a : W.LabelsAt v)
    {c : ℂ} (h : Ready (c • W.ketAt f v a))
    (i : h.unpaired) (x y : W.Row v a i.val) :
    tag A (W.point v a i.val) x = tag A (W.point v a i.val) y :=
  retained_constant H avail A v a i.val
    ((W.compatibleSet f v a h).free i.val (Finset.mem_filter.mp i.property).2) x y

end Holant.Pauli.Sites.Selection
