import Holant.ResidueRegisteredFreeValue
import Holant.ResidueRegisteredCollapse
import Holant.ClassicalUniformPrefixSlot
import Holant.ClassicalTerminalPacketHistory

/-! A source point determines a physical mask at every sector with
the same unpaired slot, including the one-dimensional case. -/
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

open Conditional History

include H hf in
theorem starts_ready {v : V} (a : W.LabelsAt v) (j : W.Positions v) {κ : ℂ}
    (ready : Ready (κ • W.ketAt f v a)) :
    W.starts f (W.point v a j) ↔ ready.Free j := by
  refine ⟨fun src k e => ?_,fun free => ⟨v,a,κ,ready,j,free,rfl⟩⟩
  exact W.starts_no_localBond f H hf _ src ⟨W.point v a k,v,a,κ,ready,j,k,e,rfl,rfl⟩

include H hf hs in
theorem realize_starts (v : V) (initial : W.LabelsAt v) (j : W.Positions v) :
    (W.item ⟨v,j.1⟩).Realizes j.2 (fun u => W.starts f ⟨⟨v,j.1⟩,u,j.2⟩) := by
  let packets := W.history H v initial
  let h := (W.history H v initial).join packets
  let tag (z : h.J) := z.1 j.1
  let live (z : h.J) := W.ketAt f v z.1 ≠ 0
  let full (z : h.J) := W.starts f (W.point v z.1 j)
  obtain ⟨M,pos,gate,shape⟩ := W.conditioned_slot_center H v initial packets f (hf.available v) hf.ready j
  have read := Display.keep_left H packets.code (W.history_reads_block H v initial j.1)
  have cover (u) : ∃ z,tag z = u ∧ live z := by
    obtain ⟨a,label,occ⟩ := W.branch_at_label hs v j.1 u
    exact ⟨(a,initial),label,occ⟩
  refine (W.item ⟨v,j.1⟩).realize_histories j.2 H h tag live full M read gate pos ?_ cover _
    (fun u src => hit_witnessed H hf _ ((Oracle.Propagation.closed (W.starts f) (W.link f)).1
      ⟨⟨v,j.1⟩,u,j.2⟩ src)) ?_
  · obtain ⟨c,_,ready⟩ := hf.ready v
    intro z
    have choose (ok : live z) := W.free_value f H hf z.1 j (ready z.1 ok) ((shape z.1 z.2).2 _ (ready z.1 ok))
    refine ⟨fun dead => (shape z.1 z.2).1 (not_ne_iff.mp dead),?_,?_⟩
    · exact fun ok missing => (choose ok).2 (mt (W.starts_ready f H hf z.1 j (ready z.1 ok)).mpr missing)
    · exact fun ok src => (choose ok).1 ((W.starts_ready f H hf z.1 j (ready z.1 ok)).mp src)
  · intro u
    constructor
    · intro src
      obtain ⟨z,eq,ok⟩ := cover u
      subst u
      exact ⟨z,rfl,ok,src⟩
    · rintro ⟨z,rfl,_,src⟩
      exact src

end Holant.Pauli.Sites.Selection
