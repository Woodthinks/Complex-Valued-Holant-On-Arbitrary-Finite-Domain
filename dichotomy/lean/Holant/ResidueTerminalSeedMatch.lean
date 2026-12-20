import Holant.ResidueTerminalPhysicalSeed
import Holant.ResidueTerminalVisitExit
import Holant.ResidueTerminalVisitRecover
import Holant.ClassicalRouteSeedDeterminacy

/-! Transport free local source points between the terminal book and
the executable padded-point propagation graph. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Data Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {enc : X → Word} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ) (x : X)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "Q" => Data.TerminalAlphabet.VisitRequest S d d
local notation "W" => (model x).model.scan.Selection
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

omit [(x : X) → Fintype (J x)] in
theorem pointFreeSeed_of_physical
    (joint : JointFrame.Aligned d ((Data.wireIndex S).inspect enc) (l.pull Sigma.fst)
      heads.P heads.guardedSlot) (bond : Q → Prop)
    (f : ∀ v,Change.Config (Pauli.Local (ports (G x)) (fun _ => D) v) → ℂ)
    (hf : (W).Flat f)
    (liveMatch : ∀ (u : (W).Point) (a : (W).LabelsAt u.1.1) (j : (W).Positions u.1.1),
      heads.visitCompressedLive joint (heads.physicalVisitRequest x u a j) ↔ (W).ketAt f u.1.1 a ≠ 0)
    (localMatch : ∀ u v : (W).Point,
      heads.pointLocalBond (heads.visitCompressedLive joint) bond x (heads.encodePoint x u) (heads.encodePoint x v) ↔
        (W).localBond f u v)
    (u : (W).Point) (start : (W).starts f u) :
    heads.pointFreeSeed (heads.visitCompressedLive joint) bond x (heads.encodePoint x u) := by
  obtain ⟨a,label,c,ready,free⟩ := ((W).starts_at_point f u).mp start
  have occupied : (W).ketAt f u.1.1 a ≠ 0 := by
    intro zero
    obtain ⟨z,nonzero⟩ := ready.anchor
    simp [zero] at nonzero
  let j : (W).Positions u.1.1 := ⟨u.1.2,u.2.2⟩
  let q := heads.physicalVisitRequest x u a j
  let labels := q.labels
  let base : Q := ⟨x,(heads.encodePoint x u).1,(heads.encodePoint x u).1,labels⟩
  have source : visitSource base = (heads.encodePoint x u).2 := by
    have h := heads.physicalVisitRequest_source_point x u a j label
    exact h
  have baseLive : heads.visitCompressedLive joint base := by
    have h := (liveMatch u a j).mpr occupied
    have same := (heads.visit_compressed_finish joint q (heads.encodePoint x u).1).mpr h
    exact same
  have noBond := (W).starts_no_localBond f (model x).model.restart.valid hf u start
  refine ⟨heads.encodePoint_present x u,labels,source,baseLive,?_⟩
  intro t
  dsimp only
  rintro neighbor ⟨sectors,active,bonded⟩
  let request : Q := ⟨x,(heads.encodePoint x u).1,formalFlip t,labels⟩
  have requestLive : heads.visitCompressedLive joint request := by
    have h := (heads.visit_compressed_finish joint base (formalFlip t)).mpr baseLive
    simpa [request,base] using h
  have present : heads.pointPresent x (t,visitTarget request) := by
    have h := heads.visit_exit_point_present request active sectors
    simpa [request,formalFlip] using h
  obtain ⟨v,number⟩ := heads.encodePoint_onto_present x (t,visitTarget request) present
  have machine : heads.pointLocalBond (heads.visitCompressedLive joint) bond x
      (heads.encodePoint x u) (heads.encodePoint x v) := by
    rw [number]
    refine ⟨heads.encodePoint_present x u,present,labels,?_⟩
    exact ⟨neighbor,source,rfl,requestLive,bonded⟩
  exact noBond ⟨v,(localMatch u v).mp machine⟩

omit [(x : X) → Fintype (J x)] in
theorem physical_start_of_pointFreeSeed
    (joint : JointFrame.Aligned d ((Data.wireIndex S).inspect enc) (l.pull Sigma.fst)
      heads.P heads.guardedSlot) (bond : Q → Prop)
    (f : ∀ v,Change.Config (Pauli.Local (ports (G x)) (fun _ => D) v) → ℂ)
    (hf : (W).Flat f)
    (liveMatch : ∀ (u : (W).Point) (a : (W).LabelsAt u.1.1) (j : (W).Positions u.1.1),
      heads.visitCompressedLive joint (heads.physicalVisitRequest x u a j) ↔ (W).ketAt f u.1.1 a ≠ 0)
    (bondMatch : ∀ (u : (W).Point) (a : (W).LabelsAt u.1.1) (c : ℂ)
      (ready : Change.Ready (c • (W).ketAt f u.1.1 a)) (j : (W).Positions u.1.1),
      bond (heads.physicalVisitRequest x u a j) ↔ ready.Bond ⟨u.1.2,u.2.2⟩ j)
    (u : (W).Point) (seed : heads.pointFreeSeed (heads.visitCompressedLive joint) bond x (heads.encodePoint x u)) :
    (W).starts f u := by
  obtain ⟨_,labels,source,baseLive,free⟩ := seed
  let base : Q := ⟨x,(heads.encodePoint x u).1,(heads.encodePoint x u).1,labels⟩
  have sectors := heads.visit_compressed_sectors_live joint base baseLive
  obtain ⟨a,labelsEq⟩ := heads.physicalVisitRequest_labels_recover x u labels sectors
  let i : (W).Positions u.1.1 := ⟨u.1.2,u.2.2⟩
  let first := heads.physicalVisitRequest x u a i
  have firstSource : visitSource first = (heads.encodePoint x u).2 := by
    unfold visitSource
    exact (congrArg ((S x).visitLabel (heads.encodePoint x u).1) (labelsEq i)).trans source
  have label : a u.1.2 = u.2.1 := by
    apply (heads.routeBlockNames x ⟨u.1,u.2.2⟩).injective
    rw [← heads.physicalVisitRequest_source x u a i]
    exact firstSource
  have firstLive : heads.visitCompressedLive joint first := by
    have h := (heads.visit_compressed_finish joint base first.finish).mpr baseLive
    have eq : first = (⟨x,(heads.encodePoint x u).1,first.finish,labels⟩ : Q) := by
      rw [← labelsEq i]
      rfl
    rwa [eq]
  have occupied := (liveMatch u a i).mp firstLive
  obtain ⟨c,_,makeReady⟩ := hf.ready u.1.1
  let ready := makeReady a occupied
  apply ((W).starts_at_point f u).mpr
  refine ⟨a,label,c a,ready,?_⟩
  intro j paired
  let request := heads.physicalVisitRequest x u a j
  let t := (heads.encodePoint x ((W).point u.1.1 a j)).1
  have eq : request = (⟨x,(heads.encodePoint x u).1,formalFlip t,labels⟩ : Q) := by
    rw [← labelsEq j]
    rfl
  have noBond : (S request.origin).formalVisit request.start request.finish →
      ¬(heads.visitPortSectorsLive request ∧ heads.visitActive request ∧ bond request) := by
    rw [eq]
    exact free t
  have neighbor := heads.physicalVisitRequest_local x u a j paired.2.1.symm
  have active := heads.physicalVisitRequest_active x u a j label paired.2.1.symm
  have sectors := heads.physicalVisitRequest_live x u a j
  have actualBond := (bondMatch u a (c a) ready j).mpr paired
  exact noBond neighbor ⟨sectors,active,actualBond⟩

omit [(x : X) → Fintype (J x)] in
theorem pointFreeSeed_iff_physical
    (joint : JointFrame.Aligned d ((Data.wireIndex S).inspect enc) (l.pull Sigma.fst)
      heads.P heads.guardedSlot) (bond : Q → Prop)
    (f : ∀ v,Change.Config (Pauli.Local (ports (G x)) (fun _ => D) v) → ℂ)
    (hf : (W).Flat f)
    (liveMatch : ∀ (u : (W).Point) (a : (W).LabelsAt u.1.1) (j : (W).Positions u.1.1),
      heads.visitCompressedLive joint (heads.physicalVisitRequest x u a j) ↔ (W).ketAt f u.1.1 a ≠ 0)
    (bondMatch : ∀ (u : (W).Point) (a : (W).LabelsAt u.1.1) (c : ℂ)
      (ready : Change.Ready (c • (W).ketAt f u.1.1 a)) (j : (W).Positions u.1.1),
      bond (heads.physicalVisitRequest x u a j) ↔ ready.Bond ⟨u.1.2,u.2.2⟩ j)
    (localMatch : ∀ u v : (W).Point,
      heads.pointLocalBond (heads.visitCompressedLive joint) bond x (heads.encodePoint x u) (heads.encodePoint x v) ↔
        (W).localBond f u v)
    (u : (W).Point) :
    heads.pointFreeSeed (heads.visitCompressedLive joint) bond x (heads.encodePoint x u) ↔ (W).starts f u :=
  ⟨heads.physical_start_of_pointFreeSeed x joint bond f hf liveMatch bondMatch u,
    heads.pointFreeSeed_of_physical x joint bond f hf liveMatch localMatch u⟩

end Holant.Oracle.Modular.TerminalProjectors
