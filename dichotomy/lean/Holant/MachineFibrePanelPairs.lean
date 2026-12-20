import Holant.MachineFibrePairClear
import Holant.MachineFibreRoutePadding
import Holant.MachineRoutePanel

/-! Run the numerical route over the input field of the fibre, independently
of the extension chosen by the solver for its Pauli charts. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre
open Matrix Oracle Oracle.Tour Oracle.Routing ClassicalSum ClassicalSum.Cycle
  Oracle.Chart.Transfer Pauli.Route
open scoped Classical
attribute [local instance] tupleSort Holant.ClassicalSum.Family.tupleEq

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq K] {w : ℕ}
  {B : Fibre K}

set_option genSizeOf false in
set_option genInjectivity false in
/-- The data on an occupied choice are local to the physical route and the
terminal comparisons. They are independent of all solver anchor choices. -/
structure PanelPairs (P : Panel w) (x : P.choice) (tiles : ∀ v,TerminalComparison B Ω v) where
  D : Type
  [ambient : Fintype D]
  n : ℕ
  t : ℕ
  r : ℕ
  site : Transfer.Local P.choice P.U.I n t r K
  guide : Guide n t
  embed : Fin B.n ↪o Fin n
  num : Fin r ≃ D × D
  actual : Transfer.ActualVisits site guide x
  routing : actual.CyclicRouting B.circle.pairing embed
  registered : B.LoadLive → actual.RegisteredReturns embed (numberedRegroup num)
  trials : (∀ i,((site.batchRegrouped guide (numberedRegroup num)).trial i).accepts x) ↔
    ∀ i,(P.batch.trial i).accepts x
  letters : End B.n → Type
  [finite : ∀ s,Fintype (letters s)]
  number : ∀ s,letters s ≃ Fin (B.w s.1)
  lift : ∀ s,Transfer.SlotLift (actual.slotProjector embed num (algebraMap K Ω) s) (letters s)
  law : ∀ s,(lift s).TraceLaw
  first : ∀ i : B.Order,
    let s := B.ports (i,false)
    let u := Pairing.flip (B.ports (i,true))
    actual.PureStep embed num (algebraMap K Ω) lift s u (fun a b =>
      (tiles i.1).localFactor.pure i.2 (number u b) (number s a))
  last : ∀ i : B.Order,
    let s := B.ports (i,true)
    let u := Pairing.flip (B.ports (i,false))
    actual.PureStep embed num (algebraMap K Ω) lift s u (fun a b =>
      (tiles i.1).localFactor.pure i.2 (number s a) (number u b))

namespace PanelPairs

variable {P : Panel w} {x : P.choice} {tiles : ∀ v,TerminalComparison B Ω v}
  (H : PanelPairs P x tiles) {d : ℕ}

def slots (z : B.Marks) (hz : B.valid z) (small : ∀ i,B.w i ≤ d) :
    let _ := H.ambient
    H.actual.PureSlots B.circle.pairing H.embed H.num (algebraMap K Ω) (fun s =>
      (B.circle.pairing.pad B.w (B.circle.arc (B.matrices z)) d s).map (algebraMap K Ω)) := by
  let _ := H.ambient
  let _ := H.finite
  exact localPairSlots z hz small H.actual H.embed H.num (algebraMap K Ω) tiles
    H.letters H.number H.lift H.law H.first H.last

variable {L : Type} [Field L] [Algebra K L] {p a b : ℕ} [CharP K p] [CharP L p]
  {c : B.Valid d a Ω} {θ : L →ₐ[K] Ω} {hp : d < p}

include H in
theorem clear [DecidableEq L] (positive : 0 < d) (F : Placed c θ hp)
    (names : F.A.register.Naming P.wire d b)
    (live : (∑ u,Block.lines (some (F.block names)) u) ≠ 0) :
    Block.clear (some (F.block names)) ↔ ∀ i,(P.batch.trial i).accepts x := by
  let _ := H.ambient
  have hd : (d : K) ≠ 0 := fun h =>
    hp.not_ge (Nat.le_of_dvd positive ((CharP.cast_eq_zero_iff K p d).mp h))
  let N := B.circle.pairing.pad B.w (B.circle.arc (B.matrices F.z)) d
  let R := H.routing.native (RingHom.id K) N hd
  let π := numberedRegroup H.num
  have native : R.NativeTrace π := by
    apply H.routing.trace (RingHom.id K) N hd π (H.registered (F.loadLive names live))
    intro q _ follows _
    exact Transfer.ActualVisits.PureSlots.compare_cyclic (num:=H.num) (j:=algebraMap K Ω)
      (RingHom.id K) N H.routing hd (H.slots F.z F.hz c.small) q follows
  refine (F.clear_iff_pure_walks names).trans (Iff.trans ?_ H.trials)
  refine Iff.trans ?_ (R.support π native)
  apply Pairing.walks_live_of_embedding H.embed (B.circle.pairing.extend_advance H.embed)
    (fun s h => R.inactive s (fun active => h active.1))
  intro i
  rw [extendCoefficients_trace]
  exact Iff.rfl

end PanelPairs
end Holant.Quadratic.Mixed.WeylNetwork.Fibre
