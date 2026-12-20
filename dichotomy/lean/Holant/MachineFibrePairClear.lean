import Holant.MachineFibreSlotEntries
import Holant.MachineTerminalFibreValidity

/-! A local comparison in each direction of each pure pair suffices for
the created block. Choosing the anchors never alters these comparisons. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Transfer.ActualVisits
open Matrix Tour ClassicalSum.Cycle ClassicalSum.Cycle.Transition Oracle.Chart.Transfer
open scoped Classical

variable {X I L Ω D : Type} [Field L] [Field Ω] [Fintype D]
  {m n t r : ℕ} {T : Local X I n t r L} {G : Guide n t} {x : X}
  (A : ActualVisits T G x) (e : Fin m ↪o Fin n)
  (num : Fin r ≃ D × D) (j : L →+* Ω)
  {letters : End m → Type} [∀ s,Fintype (letters s)]
  (lift : ∀ s,SlotLift (A.slotProjector e num j s) (letters s))

/-- The native coefficient of an ordered pair is read up to a nonzero scalar. -/
def PureStep (s u : End m) (entry : letters s → letters u → Ω) : Prop :=
  ∃ (M : Matrix (letters s) (letters u) Ω) (N : Matrix (letters u) (letters s) Ω),
    M * N = 1 ∧ N * M = 1 ∧
    A.slotTransfer e num j s u =
      C ((lift s).bridge (lift u) M N) ((lift u).bridge (lift s) N M) ∧
    ∃ c : Ω,c ≠ 0 ∧ ∀ a b,entry a b = c * M a b

variable {A e num j lift}

theorem PureStep.scale {s u : End m} {entry : letters s → letters u → Ω}
    (h : A.PureStep e num j lift s u entry) {c : Ω} (hc : c ≠ 0)
    (other : letters s → letters u → Ω) (eq : ∀ a b,other a b = c * entry a b) :
    A.PureStep e num j lift s u other := by
  obtain ⟨M,N,mn,nm,visit,k,hk,read⟩ := h
  refine ⟨M,N,mn,nm,visit,c*k,mul_ne_zero hc hk,?_⟩
  intro a b
  rw [eq,read,mul_assoc]

end Holant.Oracle.Transfer.ActualVisits

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre
open Matrix Oracle Oracle.Tour Channel.Filtration.Rigid
open scoped Classical

variable {K : Type} [Field K] (B : Fibre K) (Q : Pieces.Matrices K B.left B.right)

theorem arc_first (i : B.Order) (a : B.left i) (b : B.right i) :
    B.circle.arc Q (B.ports (i,false)) a.val b.val = Q i b a := by
  unfold Circle.arc
  change (let j := B.ports.symm (B.ports (i,false));
    if j.2 then B.circle.raw Q j.1 b.val a.val else B.circle.raw Q j.1 a.val b.val) = _
  rw [Equiv.symm_apply_apply]
  change B.circle.raw Q i a.val b.val = _
  unfold Circle.raw
  erw [dite_eq_left a.isLt,dite_eq_left b.isLt]
  rfl

theorem arc_last (i : B.Order) (a : B.left i) (b : B.right i) :
    B.circle.arc Q (B.ports (i,true)) b.val a.val = Q i b a := by
  unfold Circle.arc
  change (let j := B.ports.symm (B.ports (i,true));
    if j.2 then B.circle.raw Q j.1 a.val b.val else B.circle.raw Q j.1 b.val a.val) = _
  rw [Equiv.symm_apply_apply]
  change B.circle.raw Q i a.val b.val = _
  unfold Circle.raw
  erw [dite_eq_left a.isLt,dite_eq_left b.isLt]
  rfl

section Entries
open ClassicalSum ClassicalSum.Cycle Oracle.Chart.Transfer Pauli.Route

variable {B} {Ω E X I D : Type} [Field Ω] [Field E] [Algebra K Ω] [Fintype D]
  {n t r d : ℕ} {T : Transfer.Local X I n t r E} {G : Guide n t} {x : X}

/-- A nonzero anchor reads the same pair as the slot transition in both
directions, even when the route and the solver use different fields. -/
def localPairSlots (z : B.Marks) (hz : B.valid z) (small : ∀ i,B.w i ≤ d)
    (A : Transfer.ActualVisits T G x) (e : Fin B.n ↪o Fin n)
    (num : Fin r ≃ D × D) (j : E →+* Ω)
    (tiles : ∀ v,TerminalComparison B Ω v)
    (letters : End B.n → Type) [∀ s,Fintype (letters s)]
    (number : ∀ s,letters s ≃ Fin (B.w s.1))
    (lift : ∀ s,Transfer.SlotLift (A.slotProjector e num j s) (letters s))
    (law : ∀ s,(lift s).TraceLaw)
    (first : ∀ i : B.Order,
      let s := B.ports (i,false)
      let u := Pairing.flip (B.ports (i,true))
      A.PureStep e num j lift s u (fun a b =>
        (tiles i.1).localFactor.pure i.2 (number u b) (number s a)))
    (last : ∀ i : B.Order,
      let s := B.ports (i,true)
      let u := Pairing.flip (B.ports (i,false))
      A.PureStep e num j lift s u (fun a b =>
        (tiles i.1).localFactor.pure i.2 (number s a) (number u b))) :
    A.PureSlots B.circle.pairing e num j (fun s =>
      (B.circle.pairing.pad B.w (B.circle.arc (B.matrices z)) d s).map (algebraMap K Ω)) := by
  refine Transfer.ActualVisits.PureSlots.ofCoefficients A B.circle.pairing e num j
    B.w small (B.circle.arc (B.matrices z)) (algebraMap K Ω) letters number lift law ?_
  intro s
  obtain ⟨⟨i,side⟩,rfl⟩ := B.ports.surjective s
  have advance : B.circle.pairing.advance (B.ports (i,side)) =
      Pairing.flip (B.ports (i,!side)) :=
    congrArg Pairing.flip (B.circle.turned i side)
  obtain ⟨k,hk,eq⟩ := ((tiles i.1).localFactor.factor.anchor (hz i.1)).2.2 i.2
  change (B.matrices z i).map (algebraMap K Ω) = k • (tiles i.1).localFactor.pure i.2 at eq
  have value (a : B.left i) (b : B.right i) : algebraMap K Ω (B.matrices z i b a) =
      k * (tiles i.1).localFactor.pure i.2 b a := congrArg (fun M => M b a) eq
  rw [advance]
  cases side
  · refine (first i).scale hk (fun a b => algebraMap K Ω
      (B.circle.arc (B.matrices z) (B.ports (i,false))
        (number _ a).val (number _ b).val)) ?_
    intro a b
    exact (congrArg (algebraMap K Ω) (B.arc_first (B.matrices z) i
      (number _ a) (number (Pairing.flip (B.ports (i,true))) b))).trans (value _ _)
  · refine (last i).scale hk (fun a b => algebraMap K Ω
      (B.circle.arc (B.matrices z) (B.ports (i,true))
        (number _ a).val (number _ b).val)) ?_
    intro a b
    exact (congrArg (algebraMap K Ω) (B.arc_last (B.matrices z) i
      (number (Pairing.flip (B.ports (i,false))) b) (number _ a))).trans (value _ _)


end Entries

namespace Placed
open ClassicalSum ClassicalSum.Cycle Oracle.Chart.Transfer Pauli.Route

variable {L Ω : Type} [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
  {p d w : ℕ} [CharP L p] {B : Fibre K} {c : B.Valid d w Ω}
  {θ : L →ₐ[K] Ω} {hp : d < p} (F : Placed c θ hp)
  {J : Type} {b : ℕ} (names : F.A.register.Naming J d b)
  {X I D : Type} [Fintype D] {n t r : ℕ} [DecidableEq L]
  {T : Transfer.Local X I n t r L} {G : Guide n t} {x : X}

/-- Each port contributes its own forward and reverse transition. Their
endpoint charts and the slot trace law may vary over the pure wires. -/
theorem clear_iff_local_pairs (positive : 0 < d) (e : Fin B.n ↪o Fin n)
    (A : Transfer.ActualVisits T G x) (H : A.PureRouting B.circle.pairing e)
    (num : Fin r ≃ D × D)
    (tiles : ∀ v,TerminalComparison B Ω v)
    (letters : End B.n → Type) [∀ s,Fintype (letters s)]
    (number : ∀ s,letters s ≃ Fin (B.w s.1))
    (lift : ∀ s,Transfer.SlotLift (A.slotProjector e num θ.toRingHom s) (letters s))
    (law : ∀ s,(lift s).TraceLaw)
    (first : ∀ i : B.Order,
      let s := B.ports (i,false)
      let u := Pairing.flip (B.ports (i,true))
      A.PureStep e num θ.toRingHom lift s u (fun a b =>
        (tiles i.1).localFactor.pure i.2 (number u b) (number s a)))
    (last : ∀ i : B.Order,
      let s := B.ports (i,true)
      let u := Pairing.flip (B.ports (i,false))
      A.PureStep e num θ.toRingHom lift s u (fun a b =>
        (tiles i.1).localFactor.pure i.2 (number s a) (number u b))) :
    Block.clear (some (F.block names)) ↔
      ∀ i,((T.batchRegrouped G (numberedRegroup num)).trial i).accepts x := by
  apply F.clear_iff_pure_slots names positive e A H num
  exact localPairSlots F.z F.hz c.small A e num θ.toRingHom tiles letters number lift law first last

end Placed
end Holant.Quadratic.Mixed.WeylNetwork.Fibre
