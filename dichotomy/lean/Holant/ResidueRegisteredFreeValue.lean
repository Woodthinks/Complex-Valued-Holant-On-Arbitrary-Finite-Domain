import Holant.ClassicalRouteSeedDeterminacy
import Holant.ClassicalRouteRegisteredPhase
import Holant.ClassicalUniformPrefixAdvance
import Holant.ClassicalUniformPrefixValue
import Holant.ResidueRegisteredMask

/-! The identity packet already fills a dimension-one slot. This
reconciles the prefix test with the physical definition of a source. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel
open scoped Classical

theorem scalar_packet_one {X A B I : Type} [Fintype X]
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype I] [AddCommGroup I] (U : Matrix X (A × B) ℂ) (T : Projective A I)
    (one : Fintype.card A ≤ 1) :
    scalarSlotCenter U = ∑ i,outer (packetLine U T i) := by
  have card : Fintype.card A = 1 := one.antisymm Fintype.card_pos
  have single : Fintype.card I = 1 := by rw [T.cardinality,card,one_pow]
  obtain ⟨inst⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp single
  let _ := inst
  rw [scalarSlotCenter,← packetLine_total U T,Fintype.sum_unique,Fintype.sum_unique,
    Fintype.card_prod,card]
  simp

end Holant.Pauli.Slot.Hilbert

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

include H hf in
theorem free_value {v : V} (a : W.LabelsAt v) (j : W.Positions v) {κ : ℂ}
    (ready : Ready (κ • W.ketAt f v a))
    {M : Op ((D × D) × (D × D))}
    (shape : PrefixValue ((W.item ⟨v,j.1⟩).L.position j.2 (a j.1)) (ready.unpairedSlot j) M) :
    PrefixValue ((W.item ⟨v,j.1⟩).L.position j.2 (a j.1)) (ready.Free j) M := by
  constructor
  · intro free
    by_cases large : 1 < ready.ranks.dim j
    · exact shape.1 ⟨large,fun k hn h => free k ⟨large,hn,h⟩⟩
    have start : W.starts f (W.point v a j) := ⟨v,a,κ,ready,j,free,rfl⟩
    have mark := hit_witnessed H hf _ ((Oracle.Propagation.closed (W.starts f) (W.link f)).1 _ start)
    let P := (W.item ⟨v,j.1⟩).recover (a j.1) j.2 mark
    refine ⟨P.n,P.group,P.T,?_⟩
    rw [shape.2 (fun h => large h.1)]
    exact scalar_packet_one _ _ (le_of_not_gt large)
  · intro paired
    exact shape.2 fun h => paired fun k e => h.2 k e.2.1 e.2.2

end Holant.Pauli.Sites.Selection
