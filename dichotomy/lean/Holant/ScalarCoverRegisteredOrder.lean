import Holant.ScalarCoverRegisteredPairs
import Holant.MachineCycleNumbering

/-! The retained ends inherit the order of the actual formal axis
numbers used by the guide. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local Oracle.Tour
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus
open scoped Classical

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
  (hal : Aligned N.sides pin) (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)
  {m : ℕ} (formal : AxisWire (W:=W) (pin:=pin) (Ω:=Ω) ↪ Fin m)

def formalRetained : B.KeptWire edge x ↪ Fin m :=
  ⟨fun q => formal q.val,fun _ _ e => Subtype.ext (formal.injective e)⟩

def orderedRetainedNumber := numberingOfEmbedding (B.formalRetained edge x formal)

def orderedRetainedEmbed := orderedImage (B.formalRetained edge x formal)

omit [Fintype Ω] [DecidableEq Ω] in
theorem retainedPairEnds_axis (p : CoverRetainedPair x T) (b : Bool) :
    let e := B.retainedPairEnds edge x h hal T (.inr (p,b))
    (e.1.val,e.2) = B.axisPin edge ⟨p.1,(retainedPairPort x T p b).val⟩ := by
  dsimp only
  rw [B.retainedPairEnds_pair edge x h hal T p b]
  apply Prod.ext
  · exact (congrArg Subtype.val (B.fibreKeptEnds_first edge x h hal p.1 (retainedPairPort x T p b))).trans
      (B.keptArg_index edge x h hal p.1 (retainedPairPort x T p b))
  · rfl

omit [DecidableEq Ω] in
theorem orderedRetainedEnd (p : CoverRetainedPair x T) (b : Bool) :
    let e := B.retainedPairEnds edge x h hal T (.inr (p,b))
    let q := B.axisPin edge ⟨p.1,(retainedPairPort x T p b).val⟩
    End.onWires (B.orderedRetainedEmbed edge x formal) (B.orderedRetainedNumber edge x formal e.1,e.2) =
      (formal q.1,q.2) := by
  dsimp only
  rw [orderedRetainedEmbed,orderedRetainedNumber,orderedImage_end]
  exact congrArg (fun q : AxisWire (W:=W) (pin:=pin) (Ω:=Ω) × Bool => (formal q.1,q.2))
    (B.retainedPairEnds_axis edge x h hal T p b)

omit [DecidableEq D] [Fintype Ω] [DecidableEq Ω] in
theorem retained_pair_of_bond (u : Ω × V) {i j : W.Positions u.2}
    (bond : (T u).ready.Bond i j) (keep : i ∈ retained x u) :
    ∃ (p : CoverRetainedPair x T) (b : Bool),
      (⟨p.1,(retainedPairPort x T p b).val⟩ : AxisEnds (W:=W)) = ⟨u,i⟩ ∧
      (⟨p.1,(retainedPairPort x T p (!b)).val⟩ : AxisEnds (W:=W)) = ⟨u,j⟩ := by
  rcases lt_or_gt_of_ne ((Fintype.equivFin (W.Positions u.2)).injective.ne bond.2.1.symm) with lt|gt
  · exact ⟨⟨u,⟨⟨(i,j),bond,lt⟩,keep⟩⟩,false,rfl,rfl⟩
  · let q : (T u).ready.Pairs := ⟨(j,i),bond.flip,gt⟩
    let R := W.compatibleSet f u.2 (x u.1 u.2).val (T u).ready
    have kept : j ∈ retained x u := (R.pairs q).mpr keep
    exact ⟨⟨u,⟨q,kept⟩⟩,true,rfl,rfl⟩

def coverFormalEnd (q : AxisEnds (W:=W) (Ω:=Ω)) : End m :=
  let w := B.axisPin edge q
  (formal w.1,w.2)

omit [Fintype Ω] [DecidableEq Ω] in
include h hal in
theorem retained_of_inactive (u : Ω × V) (i : W.Positions u.2) {active : Prop}
    (spec : active ↔ ¬ W.hit f (B.axisEndPoint edge x (B.axisPin edge ⟨u,i⟩)))
    (inactive : ¬ active) : i ∈ retained x u := by
  apply (B.axisRetained_row edge x h hal u i).mp
  apply (B.axisRetained_end edge x h hal (B.axisPin edge ⟨u,i⟩)).mpr
  exact not_not.mp (fun no => inactive (spec.mpr no))

omit [Fintype Ω] [DecidableEq Ω] in
include h hal in
theorem retained_through_visits (p : Oracle.Tour.Path m)
    (site : Fin (p.steps+1) → Ω × V) (left right : ∀ i, W.Positions (site i).2)
    (bond : ∀ i, (T (site i)).ready.Bond (left i) (right i))
    (enter : ∀ i, B.coverFormalEnd edge formal ⟨site i,left i⟩ = p.position i)
    (exit : ∀ i, Oracle.Tour.Pairing.flip (B.coverFormalEnd edge formal ⟨site i,right i⟩) =
      p.position (finRotate _ i))
    (first : left 0 ∈ retained x (site 0)) : ∀ i, left i ∈ retained x (site i) := by
  intro i
  induction i using Fin.induction with
  | zero => exact first
  | succ i ih =>
    let u := site i.castSucc
    let r := W.compatibleSet f u.2 (x u.1 u.2).val (T u).ready
    let a := left i.castSucc
    let b := right i.castSucc
    have e := bond i.castSucc
    have hout : b ∈ retained x u := by
      rcases lt_or_gt_of_ne ((Fintype.equivFin (W.Positions u.2)).injective.ne e.2.1.symm) with lt|gt
      · exact (r.pairs ⟨(a,b),e,lt⟩).mp ih
      · exact (r.pairs ⟨(b,a),e.flip,gt⟩).mpr ih
    have hwire : (B.axisPin edge ⟨u,b⟩).1 = (B.axisPin edge ⟨site i.succ,left i.succ⟩).1 := by
      apply formal.injective
      exact (congrArg Prod.fst (exit i.castSucc)).trans
        ((congrArg (Prod.fst ∘ p.position) (finRotate_of_lt i.isLt)).trans
          (congrArg Prod.fst (enter i.succ)).symm)
    have hkeep := (B.axisRetained_row edge x h hal u b).mpr hout
    rw [hwire] at hkeep
    exact (B.axisRetained_row edge x h hal (site i.succ) (left i.succ)).mp hkeep

omit [DecidableEq Ω] in
theorem orderedRetainedVisits_of_bonds (p : Oracle.Tour.Path m)
    (visit : ∀ k : Fin (p.steps+1), ∃ (u : Ω × V) (i j : W.Positions u.2),
      (T u).ready.Bond i j ∧ i ∈ retained x u ∧ B.coverFormalEnd edge formal ⟨u,i⟩ = p.position k ∧
        Oracle.Tour.Pairing.flip (B.coverFormalEnd edge formal ⟨u,j⟩) = p.position (finRotate _ k)) :
    ∃ (pair : Fin (p.steps+1) → CoverRetainedPair x T) (side : Fin (p.steps+1) → Bool),
      (∀ i, let e := B.retainedPairEnds edge x h hal T (.inr (pair i,side i))
        End.onWires (B.orderedRetainedEmbed edge x formal) (B.orderedRetainedNumber edge x formal e.1,e.2) = p.position i) ∧
      (∀ i, let e := B.retainedPairEnds edge x h hal T (.inr (pair i,!(side i)))
        End.onWires (B.orderedRetainedEmbed edge x formal)
          (Oracle.Tour.Pairing.flip (B.orderedRetainedNumber edge x formal e.1,e.2)) = p.position (finRotate _ i)) := by
  have w (k : Fin (p.steps+1)) : ∃ (q : CoverRetainedPair x T) (b : Bool),
      B.coverFormalEnd edge formal ⟨q.1,(retainedPairPort x T q b).val⟩ = p.position k ∧
      Oracle.Tour.Pairing.flip (B.coverFormalEnd edge formal ⟨q.1,(retainedPairPort x T q (!b)).val⟩) =
        p.position (finRotate _ k) := by
    obtain ⟨u,i,j,hij,hi,he,hf⟩ := visit k
    obtain ⟨q,b,hs,ht⟩ := retained_pair_of_bond x T u hij hi
    exact ⟨q,b,(congrArg (B.coverFormalEnd edge formal) hs).trans he,
      (congrArg (Oracle.Tour.Pairing.flip ∘ B.coverFormalEnd edge formal) ht).trans hf⟩
  choose pair side enter exit using w
  refine ⟨pair,side,fun i => (B.orderedRetainedEnd edge x h hal T formal (pair i) (side i)).trans (enter i),?_⟩
  intro i
  dsimp only
  rw [End.onWires_flip]
  exact (congrArg Oracle.Tour.Pairing.flip (B.orderedRetainedEnd edge x h hal T formal (pair i) (!(side i)))).trans (exit i)

end Holant.Pauli.Sites.Selection.Plan.Viewed
