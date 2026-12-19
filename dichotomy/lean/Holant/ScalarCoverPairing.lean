import Holant.ScalarCoverRetention
import Holant.ChannelFlagSurveyKets

/-! The two perfect matchings on the unregistered axis ends come from the
physical cover and the actual local pure pair factors. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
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
  (hal : Aligned N.sides pin)

abbrev PureWire := {q : AxisWire (W:=W) (pin:=pin) (Ω:=Ω) // ¬ B.axisRetained edge x q}
abbrev KeptWire := {q : AxisWire (W:=W) (pin:=pin) (Ω:=Ω) // B.axisRetained edge x q}

abbrev retained (u : Ω × V) := W.retainedAt f u.2 (x u.1 u.2).val

abbrev CoverBlock (u : Ω × V) := Block (f:=f) (F:=F) (A:=A) u.2 (x u.1 u.2).val

variable (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)

abbrev CoverPair := Σ u : Ω × V, (T u).ready.LeftOut (retained x u)

def pairPort (p : CoverPair x T) (b : Bool) : AxisEnds (W:=W) (Ω:=Ω) :=
  ⟨p.1, (T p.1).ready.tip p.2.val b⟩

def pureWireAt (p : CoverPair x T) (b : Bool) : B.PureWire edge x :=
  ⟨(B.axisPin edge (pairPort x T p b)).1, fun hr => by
    have hkeep := (B.axisRetained_row edge x h hal p.1 ((T p.1).ready.tip p.2.val b)).mp hr
    let R := W.compatibleSet f p.1.2 (x p.1.1 p.1.2).val (T p.1).ready
    exact (Finset.mem_compl.mp (R.endAt p.2 b).property) hkeep⟩

def pureEndAt (p : CoverPair x T × Bool) : B.PureWire edge x × Bool :=
  (B.pureWireAt edge x h hal T p.1 p.2,(B.axisPin edge (pairPort x T p.1 p.2)).2)

omit [DecidableEq D] [Fintype Ω] [DecidableEq Ω] in
theorem pairPort_injective : Function.Injective (fun q : CoverPair x T × Bool => pairPort x T q.1 q.2) := by
  rintro ⟨⟨u,p⟩,b⟩ ⟨⟨v,q⟩,c⟩ hp
  have huv : u = v := congrArg Sigma.fst hp
  subst v
  have hi : (T u).ready.tip p.val b = (T u).ready.tip q.val c := eq_of_heq (Sigma.mk.inj hp).2
  obtain ⟨h₀,h₁⟩ := (T u).ready.tips hi
  exact Prod.ext (congrArg (Sigma.mk u) (Subtype.ext h₀)) h₁

omit [Fintype Ω] [DecidableEq Ω] in
theorem pureEndAt_bijective : Function.Bijective (B.pureEndAt edge x h hal T) := by
  constructor
  · intro p q hp
    apply pairPort_injective x T
    apply (B.axisPin edge).injective
    exact Prod.ext (congrArg (fun z : B.PureWire edge x × Bool => z.1.val) hp) (congrArg (fun z : B.PureWire edge x × Bool => z.2) hp)
  · rintro ⟨e,b⟩
    let q := (B.axisPin edge).symm (e.val,b)
    have hq : B.axisPin edge q = (e.val,b) := (B.axisPin edge).apply_symm_apply (e.val,b)
    have hr : q.2 ∉ retained x q.1 := by
      intro hq₀
      have he := (B.axisRetained_row edge x h hal q.1 q.2).mpr hq₀
      rw [hq] at he
      exact e.property he
    let R := W.compatibleSet f q.1.2 (x q.1.1 q.1.2).val (T q.1).ready
    obtain ⟨⟨p,c⟩,hp⟩ := R.outside.surjective ⟨q.2,Finset.mem_compl.mpr hr⟩
    have he : pairPort x T ⟨q.1,p⟩ c = q := congrArg (Sigma.mk q.1) (congrArg Subtype.val hp)
    have ht := (congrArg (B.axisPin edge) he).trans hq
    exact ⟨(⟨q.1,p⟩,c),Prod.ext (Subtype.ext (congrArg Prod.fst ht)) (congrArg (fun z : AxisWire (W:=W) (pin:=pin) (Ω:=Ω) × Bool => z.2) ht)⟩

def pureEnds : CoverPair x T × Bool ≃ B.PureWire edge x × Bool :=
  Equiv.ofBijective (B.pureEndAt edge x h hal T) (B.pureEndAt_bijective edge x h hal T)

omit [Fintype Ω] [DecidableEq Ω] in
theorem pureEnds_first (p : CoverPair x T) (b : Bool) :
    (B.pureEnds edge x h hal T (p,b)).1.val = (B.axisPin edge (pairPort x T p b)).1 := rfl

def keptEnds : (Σ u : Ω × V, ↥(retained x u)) ≃ (Σ _ : B.KeptWire edge x, Bool) :=
  let e₀ : (Σ u : Ω × V, ↥(retained x u)) ≃
      {q : AxisEnds (W:=W) (Ω:=Ω) // q.2 ∈ retained x q.1} :=
    ⟨fun q => ⟨⟨q.1,q.2.val⟩,q.2.property⟩,fun q => ⟨q.val.1,⟨q.val.2,q.property⟩⟩,
      fun _ => rfl, fun _ => rfl⟩
  let e₁ : {q : AxisEnds (W:=W) (Ω:=Ω) // q.2 ∈ retained x q.1} ≃
      {s : AxisWire (W:=W) (pin:=pin) (Ω:=Ω) × Bool // B.axisRetained edge x s.1} :=
    (B.axisPin edge).subtypeEquiv (fun q => (B.axisRetained_row edge x h hal q.1 q.2).symm)
  let e₂ : {s : AxisWire (W:=W) (pin:=pin) (Ω:=Ω) × Bool // B.axisRetained edge x s.1} ≃
      (Σ _ : B.KeptWire edge x, Bool) :=
    ⟨fun s => ⟨⟨s.val.1,s.property⟩,s.val.2⟩,fun s => ⟨(s.1.val,s.2),s.1.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  (e₀.trans e₁).trans e₂

end Holant.Pauli.Sites.Selection.Plan.Viewed
