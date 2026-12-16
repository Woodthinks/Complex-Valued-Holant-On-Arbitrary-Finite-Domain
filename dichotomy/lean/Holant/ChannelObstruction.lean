import Holant.ChannelClassical
import Holant.ChannelBlockTransfer

/-!
# Two transfer obstructions for a failed weighted marginal

Every nonprojective supported channel yields one of two explicit fixed
transfers. The classical matrix is a contraction of a power with its
conjugate. The second transfer is the rearranged restriction of a power to
one entire central subspace. Both witnesses work at all large enough lengths.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


open Filter Topology

namespace Corners.Chart
variable [DecidableEq X] [DecidableEq Y]
variable {V : K → Matrix X Y ℂ} {h : Supported V} {L : Labels} (C : Chart (fixed h) (sigma V) L)

/-- The base corner describes the multiplicity operator for one label. -/
theorem spectator_atom (i : L.Index) :
    Atom (fixed h) (C.spectatorBasis i * (C.spectatorBasis i)ᴴ) := by
  rw [C.spectator_support]
  exact C.atom _

theorem spectator_eventually_positive (i : L.Index) :
    ∀ᶠ n in atTop, (C.spectatorTransfer i n).PosDef :=
  local_transfer_positive h (C.spectator_iso i) (C.spectator_atom i)

theorem spectator_nonproduct (i : L.Index) (hi : C.Transient i) (n : ℕ) :
    ¬ProductOperator (C.spectatorTransfer i n) := by
  obtain ⟨B,hb⟩ := hi
  apply transient_nonproduct h (C.spectator_iso i) (C.spectator_atom i).mem B _ n
  rw [C.spectator_support]
  exact hb

/-- Lifting the obstruction to a whole central summand removes the need
to select an individual primitive projection in the network. -/
theorem gram_obstruction (i : L.Index) (hi : C.Transient i) :
    ∀ᶠ n in atTop, GramObstruction (C.blockTransfer i n) := by
  filter_upwards [C.spectator_eventually_positive i] with n hn
  rw [C.block_swap]
  exact swapExtend_obstruction (L.base i) hn (C.spectator_nonproduct i hi n)

theorem obstruction (hf : ¬IsProjection V) :
    (∀ᶠ n in atTop, StrictClassical (C.classicalMatrix n)) ∨
    ∃ i, ∀ᶠ n in atTop, GramObstruction (C.blockTransfer i n) := by
  rcases C.alternatives hf with hc | ⟨i,hi⟩
  · exact Or.inl (C.strict_classical hc)
  · exact Or.inr ⟨i,C.gram_obstruction i hi⟩

/-- Explicit positive length, useful for a fixed gadget substitution. -/
theorem witness (hf : ¬IsProjection V) :
    (∃ n > 0, StrictClassical (C.classicalMatrix n)) ∨
    ∃ i, ∃ n > 0, GramObstruction (C.blockTransfer i n) := by
  rcases C.obstruction hf with hc | ⟨i,hi⟩
  · exact Or.inl ((eventually_gt_atTop (0 : ℕ)).and hc).exists
  · exact Or.inr ⟨i,((eventually_gt_atTop (0 : ℕ)).and hi).exists⟩

end Corners.Chart

open Corners

theorem chart_exists [DecidableEq X] [DecidableEq Y] {V : K → Matrix X Y ℂ}
    (h : Supported V) : ∃ L, Nonempty (Chart (fixed h) (sigma V) L) := by
  obtain ⟨s,hs⟩ := fixed_atomic h
  exact chart_of_atomic hs

theorem Defect.obstruction {t : Marginal.Tensor K X Y} (d : Defect t) :
    ∃ (L : Labels) (C : Chart (fixed d.active) (sigma d.W) L),
      (∃ n > 0, StrictClassical (C.classicalMatrix n)) ∨
      ∃ i, ∃ n > 0, GramObstruction (C.blockTransfer i n) := by
  obtain ⟨L,⟨C⟩⟩ := chart_exists d.active
  exact ⟨L,C,C.witness d.fails⟩

theorem Density.alternatives [DecidableEq X] [DecidableEq Y] (R : Density X Y) :
    Matched R.matrix ∨
      ∃ (m n : ℕ) (A : Matrix X (Fin m) ℂ) (B : Matrix Y (Fin n) ℂ)
        (W : X × Y → Matrix (Fin m) (Fin n) ℂ) (h : Supported W),
        Aᴴ * A = 1 ∧ Bᴴ * B = 1 ∧ trace (choi W) = 1 ∧ choi (embed A B W) = R.matrix ∧
        ∃ (L : Labels) (C : Chart (fixed h) (sigma W) L),
          (∃ k > 0, StrictClassical (C.classicalMatrix k)) ∨
          ∃ i, ∃ k > 0, GramObstruction (C.blockTransfer i k) := by
  by_cases hm : Matched R.matrix
  · exact Or.inl hm
  obtain ⟨m,n,A,B,W,ha,hb,h,ht,he,hc⟩ := R.criterion
  obtain ⟨L,⟨C⟩⟩ := chart_exists h
  exact Or.inr ⟨m,n,A,B,W,h,ha,hb,ht,he,L,C,C.witness (mt hc.mpr hm)⟩

end Holant.Channel