import Holant.ResidueRegisteredCarriage
import Holant.ResidueRegisteredCollapse
import Holant.ClassicalTerminalPacketHistory
import Holant.ClassicalControlledTriple
import Holant.ClassicalRouteBondPoint

/-! Extract the full collection of labels reached at one local transition,
without choosing representatives of the other labels at that vertex. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Change Slot Slot.Hilbert UniformCenter
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} (W : N.Selection)
  (f : ∀ v,Config (Local I (fun _ => D) v) → ℂ)
  (H : Pauli.Physical S) (hf : W.Flat f)
  (hs : ∀ p,SupportOf (marginal I (fun _ => D) f p) (N.active p))

open Conditional History Toral
variable {v : V} (i j : W.Positions v)

variable (m : (W.item ⟨v,j.1⟩).J → Prop)

def carriedMask (u : (W.item ⟨v,i.1⟩).J) : Prop :=
  ∃ a : W.LabelsAt v,a i.1 = u ∧ W.ketAt f v a ≠ 0 ∧ W.carries f i j a (m (a j.1))

omit [DecidableEq D] in
theorem carriedMask_hit
    (safe : ∀ u,m u → W.hit f ⟨⟨v,j.1⟩,u,j.2⟩) (u)
    (reached : W.carriedMask f i j m u) : W.hit f ⟨⟨v,i.1⟩,u,i.2⟩ := by
  obtain ⟨a,rfl,_,ok,c,r,bond⟩ := reached
  have edge : W.localBond f (W.point v a i) (W.point v a j) :=
    ⟨v,a,c,r,i,j,bond,rfl,rfl⟩
  exact edge.hit.mpr (safe _ ok)

include H hf hs in
theorem realize_carriedMask (ne : i ≠ j) (initial : W.LabelsAt v)
    (src : (W.item ⟨v,j.1⟩).Realizes j.2 m)
    (safe : ∀ u,m u → W.hit f ⟨⟨v,j.1⟩,u,j.2⟩) :
    (W.item ⟨v,i.1⟩).Realizes i.2 (W.carriedMask f i j m) := by
  obtain ⟨mark,gate⟩ := src
  let P := W.item ⟨v,i.1⟩
  let Q := W.item ⟨v,j.1⟩
  let h := W.history H v initial
  let read := W.history_reads_block H v initial
  let F := W.transition f v i j
  let M (a : W.LabelsAt v) := Q.mask j.2 m mark (a j.1)
  let R (a : W.LabelsAt v) := expand (F a) (M a)ᵀ
  have inGate : h.Controls (Physical.matrices (Physical.matrices (N.P v j.1))) M :=
    Display.Reads.control H ⟨Q.panel.sectors,Q.panel.gate⟩ (read j.1) gate
  have raw : h.Controls (Physical.matrices (Physical.matrices (N.P v i.1))) R :=
    transmit_center H h (W.visit_gate i j hf H ne) inGate
  have pos (a : W.LabelsAt v) : (R a).PosSemidef :=
    (Q.mask_positive j.2 mark (a j.1)).transpose.mul_mul_conjTranspose_same (F a)
  have out := controls_power H h (Physical.matrices (Physical.matrices (N.P v i.1))) R pos raw 0
  let live (a : W.LabelsAt v) := W.ketAt f v a ≠ 0
  let full (a : W.LabelsAt v) := W.carries f i j a (m (a j.1))
  refine P.realize_histories i.2 H h (fun a => a i.1) live full _ (read i.1) out
    (fun a => powerAt_pos (pos a) 0) ?_ (W.branch_at_label hs v i.1) _
    (fun u reached => hit_witnessed H hf _ (W.carriedMask_hit f i j m safe u reached))
    (fun _ => Iff.rfl)
  intro a
  obtain ⟨c,_,ready⟩ := hf.ready v
  have value (l : live a) := W.carried_value f H hf i j ne a (m (a j.1)) (W.mask_value j m mark a)
      (pos a) rfl (ready a l)
  refine ⟨?_,fun l => (value l).2,fun l => (value l).1⟩
  intro dead
  have zero : F a = 0 := transition_inactive i j a ne (not_ne_iff.mp dead)
  exact support_zero (pos a) (by simp [R,Channel.expand,zero])

end Holant.Pauli.Sites.Selection
