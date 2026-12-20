import Holant.MachineFibreGuideMoves
import Holant.MachineFibreChosenVisit
import Holant.ResidueTerminalPhysicalBond
import Holant.ResidueTerminalVisitRecover

/-! Agreement on the chosen source sector forces the same partner
through every occupied row at the vertex. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Data Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli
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
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "Q" => Data.TerminalAlphabet.VisitRequest S d d
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc


variable (x : X) (choice : ((terminalData T G ρ e i₀ z) x).C → Fin (Fintype.card D))
local notation "ends" => Data.FormalEnd (S x) d
local notation "num" => Pauli.Sites.Selection.matrixAlphabet D
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

local notation "W" => (model x).model.scan.Selection
variable (f : ∀ v,Change.Config (Pauli.Local (ports (G x)) (fun _ => D) v) → ℂ)
  (flat : (model x).model.scan.Selection.Flat f)

include flat in
theorem chosen_partner (u v : (W).Point) (edge : (W).localBond f u v)
    (a : (W).LabelsAt u.1.1) (j : (W).Positions u.1.1)
    (name : a u.1.2 = u.2.1) (out : (W).point u.1.1 a j = v)
    {c : ℂ} (ready : Change.Ready (c • (W).ketAt f u.1.1 a)) :
    ready.Bond ⟨u.1.2,u.2.2⟩ j := by
  obtain ⟨b,labels,_,g,k,h,target⟩ := ((W).localBond_at_point f u v).mp edge
  have same : k = j := (W).guideFormal_positions b a k j (congrArg (W).guideFormal (target.trans out.symm))
  subst k
  exact Pauli.Sites.Selection.bond_same_sector (model x).model.restart.valid flat
    g ready (labels.trans name.symm) h

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
  (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (bond : (Data.TerminalAlphabet.VisitRequest (terminalData T G ρ e i₀ z) (Fintype.card D) (Fintype.card D)) → Prop)

local notation "live₀" => (heads.visitCompressedLive joint)
local notation "req" => (heads.chosenVisit x choice)

omit [(x : X) → Fintype (J x)] in
include flat in
theorem chosen_bond_of_edge
    (liveMatch : ∀ (u : (W).Point) (a : (W).LabelsAt u.1.1) (j : (W).Positions u.1.1),
      live₀ (heads.physicalVisitRequest x u a j) ↔ (W).ketAt f u.1.1 a ≠ 0)
    (bondMatch : ∀ (u : (W).Point) (a : (W).LabelsAt u.1.1) (c : ℂ)
      (ready : Change.Ready (c • (W).ketAt f u.1.1 a)) (j : (W).Positions u.1.1),
      bond (heads.physicalVisitRequest x u a j) ↔ ready.Bond ⟨u.1.2,u.2.2⟩ j)
    (s t : ends) (active : heads.visitOccupied live₀ (req s t))
    (h : heads.choiceEdge x choice f s (formalFlip t)) :
    bond (req s t) := by
  obtain ⟨u,v,hu,hv,edge⟩ := h
  have es : (heads.encodePoint x u).1 = s := congrArg Prod.fst hu
  have et : formalFlip (heads.encodePoint x v).1 = t :=
    (congrArg formalFlip (congrArg Prod.fst hv)).trans (Pairing.flip_flip _)
  subst s
  subst t
  let q := req (heads.encodePoint x u).1 (formalFlip (heads.encodePoint x v).1)
  have src : visitSource q = (heads.encodePoint x u).2 :=
    (heads.chosenVisit_source x choice _ _).trans (congrArg Prod.snd hu).symm
  have dst : visitTarget q = (heads.encodePoint x v).2 :=
    (heads.chosenVisit_target x choice _ _ active.1.1).trans (congrArg Prod.snd hv).symm
  obtain ⟨a,j,name,target,eq⟩ := heads.physicalVisitRequest_recover x u v q.labels active.1.1 src dst
    (heads.visit_compressed_sectors_live joint q active.2)
  change q = heads.physicalVisitRequest x u a j at eq
  have live : live₀ q := active.2
  change bond q
  rw [eq] at live ⊢
  obtain ⟨c,_,h⟩ := flat.ready u.1.1
  let ready := h a ((liveMatch u a j).mp live)
  exact (bondMatch u a (c a) ready j).mpr (chosen_partner x f flat u v edge a j name target ready)

end Holant.Oracle.Modular.TerminalProjectors
