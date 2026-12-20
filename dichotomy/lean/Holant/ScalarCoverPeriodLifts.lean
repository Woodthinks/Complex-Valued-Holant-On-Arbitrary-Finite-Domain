import Holant.ScalarCoverOrientedPair
import Holant.ScalarPairedCyclePeriod
import Holant.ScalarCoverUnits

/-! A step of the numbered route, including the wire crossing, is
the corresponding physical leap conjugated into the displayed frames. -/
set_option autoImplicit false
set_option maxHeartbeats 160000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local Oracle.Tour
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus
open scoped Classical

private theorem transport_pair_witness {J : Type} (X : J → Type)
    (R : ∀ a b, Matrix (X a) (X b) ℂ → Prop)
    {a b a' b' : J} (ha : a = a') (hb : b = b')
    (U : Matrix (X a) (X b) ℂ) (T : Matrix (X a') (X b') ℂ)
    (same : HEq U T) (lift : R a' b' T) : R a b U := by
  subst a
  subst b
  rw [eq_of_heq same]
  exact lift

private theorem scale_witness {J K Y : Type}
    (pred : Y → Prop) (entry : Y → Matrix J K ℂ)
    (c : ℂ) (U : Matrix J K ℂ)
    (lift : ∃ N, pred N ∧ U = entry N) :
    ∃ (d : ℂ) (N : Y), pred N ∧ c • U = d • entry N :=
  lift.elim fun N hN => ⟨c,N,hN.1,congrArg (c • ·) hN.2⟩

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed)
  {Ω : Type} [Fintype Ω] [DecidableEq Ω] {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied W f v)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))
  (hal : Aligned N.sides pin) (ho : W.Opposite F)
  (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)
  {n : ℕ} (idx : B.PureWire edge x ≃ Fin n)

omit [Fintype Ω] [DecidableEq Ω] in
private theorem routeEnd_after_pair (p : CoverPair x T) (b : Bool) :
    let e := B.routeEnds edge x h hal T idx
    let t := B.atPair edge x p.1 (T p.1) p.2 (!b)
    B.routePhysicalEnd edge x idx ((Pairing.fromEnds e).advance (e (p,b))) = (t.1,!t.2) := by
  let e := B.routeEnds edge x h hal T idx
  have joined := congrArg (fun s => B.routePhysicalEnd edge x idx (Pairing.flip s))
    (Pairing.fromEnds_join e p b)
  exact joined.trans (congrArg (fun q : AxEnd (W:=W) (pin:=pin) (Ω:=Ω) => (q.1,!q.2))
    (B.routePhysicalEnd_read edge x h hal T idx p (!b)))

private def representedLeap (a z : AxEnd (W:=W) (pin:=pin) (Ω:=Ω))
    (U : Matrix (B.axisCarrier x a.1) (B.axisCarrier x z.1) ℂ) : Prop :=
  ∃ (c : ℂ) (N : Matrix (SpaceAt (B.axisEndPoint edge x a)) (SpaceAt (B.axisEndPoint edge x z)) ℂ),
    W.Leap f (B.axisEndPoint edge x a) (B.axisEndPoint edge x z) N ∧
      U = c • (B.endFrame edge x h a * N * (B.endFrame edge x h z)ᴴ)

omit [Fintype Ω] [DecidableEq Ω] in
include hal ho in
private theorem pair_axis_represents_leap (p : CoverPair x T) (b : Bool) (c : ℂ) :
    let s := B.atPair edge x p.1 (T p.1) p.2 b
    let t := B.atPair edge x p.1 (T p.1) p.2 (!b)
    B.representedLeap edge x h s (t.1,!t.2) (c • B.pairAxis edge x h p.1 (T p.1) p.2 b) := by
  let s := B.atPair edge x p.1 (T p.1) p.2 b
  let t := B.atPair edge x p.1 (T p.1) p.2 (!b)
  let z := (t.1,!t.2)
  exact scale_witness (W.Leap f (B.axisEndPoint edge x s) (B.axisEndPoint edge x z))
    (fun N => B.endFrame edge x h s * N * (B.endFrame edge x h z)ᴴ)
    c (B.pairAxis edge x h p.1 (T p.1) p.2 b)
    (B.pairAxis_leap edge x h hal ho p.1 (T p.1) p.2 b)

omit [Fintype Ω] [DecidableEq Ω] in
include ho in
theorem paired_cast_leap
    (M : ∀ p : CoverPair x T, PairTable x T p)
    (hM : ∀ p, ∃ c : ℂ, c ≠ 0 ∧ M p = c • Book.pureRow (x p.1.1 p.1.2) (T p.1) p.2)
    (s : Oracle.Tour.End n) :
    let e := B.routeEnds edge x h hal T idx
    let a := B.routePhysicalEnd edge x idx s
    let b := B.routePhysicalEnd edge x idx ((Pairing.fromEnds e).advance s)
    ∃ (c : ℂ) (N : Matrix (SpaceAt (B.axisEndPoint edge x a)) (SpaceAt (B.axisEndPoint edge x b)) ℂ),
      W.Leap f (B.axisEndPoint edge x a) (B.axisEndPoint edge x b) N ∧
        Pairing.pairEntries (D:=B.routeCarrier edge x idx) e (B.routeTable edge x h hal T idx M) s =
          c • (B.endFrame edge x h a * N * (B.endFrame edge x h b)ᴴ) := by
  let e := B.routeEnds edge x h hal T idx
  obtain ⟨⟨p,b⟩,rfl⟩ := e.surjective s
  obtain ⟨c,_,hc⟩ := hM p
  exact transport_pair_witness (fun q : AxEnd (W:=W) (pin:=pin) (Ω:=Ω) => B.axisCarrier x q.1)
    (B.representedLeap edge x h) (B.routePhysicalEnd_read edge x h hal T idx p b)
    (B.routeEnd_after_pair edge x h hal T idx p b)
    (Pairing.pairEntries (D:=B.routeCarrier edge x idx) e (B.routeTable edge x h hal T idx M) (e (p,b)))
    (c • B.pairAxis edge x h p.1 (T p.1) p.2 b)
    (B.oriented_pair_axis edge x h hal T idx M p b c hc)
    (B.pair_axis_represents_leap edge x h hal ho T p b c)

end Holant.Pauli.Sites.Selection.Plan.Viewed
