import Holant.ClassicalPair
import Holant.ClassicalWindow

/-!
# Unique pure partners at a terminal tensor

For a rank-one pair, its full complement has rank one. Marking one
member of that pair is therefore independent of this entire complement.
The smaller-cut product identity forces its other two-slot marginals
to be full rank. In particular all nontrivial pure pairs are disjoint.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change.Ready

open Matrix Bundle
open scoped MatrixOrder ComplexOrder Kronecker
variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  {f : Config D → ℂ} (h : Ready f) {i j k : I}

def Bond (i j : I) : Prop := 1 < h.ranks.dim i ∧ j ≠ i ∧ h.ranks.rank {j,i} = 1

namespace Bond

variable {h}

theorem same (e : h.Bond i j) : h.ranks.dim j = h.ranks.dim i := by
  rcases h.ranks.pair e.1 e.2.1 with hj|hj
  · have g := h.ranks.grows e.1 hj
    rw [Finset.pair_comm,e.2.2] at g
    exact ((h.ranks.positive _).not_ge (Nat.lt_one_iff.mp g).le).elim
  exact hj.1

theorem flip (e : h.Bond i j) : h.Bond j i :=
  ⟨e.1.trans_eq e.same.symm,e.2.1.symm,by rw [Finset.pair_comm,e.2.2]⟩

theorem independent (e : h.Bond i j) : h.ranks.independent i ({j,i} : Finset I)ᶜ := by
  have t : insert i ({j,i} : Finset I)ᶜ = ({j} : Finset I)ᶜ := by
    ext x
    by_cases a : x = i
    · simp [a,e.2.1.symm]
    simp [a]
  rw [Ranks.independent,t,h.ranks.pure,h.ranks.pure,e.2.2,h.ranks.single,e.same,mul_one]

theorem unique (e : h.Bond i j) (w : h.Bond i k) : j = k := by
  classical
  by_contra ne
  have sub : ({k} : Finset I) ⊆ ({j,i} : Finset I)ᶜ := by simp [Ne.symm ne,w.2.1]
  have m := h.smaller (one D k) sub (by simp) e.1 e.independent
  have t := w.2.2
  rw [Finset.pair_comm,h.pos ((one D k).add i (by simp [w.2.1.symm])),m,
    Matrix.rank_of_isUnit _ ((h.full i).kronecker (h.full k)).isUnit,Fintype.card_prod] at t
  have s : 1 < Fintype.card (D i) := e.1
  exact ((s.trans_le (Nat.le_mul_of_pos_right _ Fintype.card_pos)).ne t.symm)

theorem extract [∀ i, DecidableEq (D i)] (e : h.Bond i j) : Nonempty (Paired f i j) :=
  h.paired e.flip.1 e.flip.2.1 e.flip.2.2

end Bond

def Free (i : I) := ∀ j, ¬ h.Bond i j

theorem free_window (h : Ready f) (i : I) (hi : h.Free i) (hd : 1 < h.ranks.dim i) :
    Nonempty (Window h i) :=
  h.window i hd (fun j ne r => hi j ⟨hd,ne,r⟩)

end Holant.Pauli.Change.Ready
