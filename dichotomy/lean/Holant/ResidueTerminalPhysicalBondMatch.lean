import Holant.ResidueTerminalVisitPhysicalActive
import Holant.ResidueTerminalPointBond
import Holant.ClassicalRouteBondPoint

/-! Match a physical hlocal bond to the machine query at its actual
source and target slots in the same occupied hlocal row. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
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

omit [(x : X) → Fintype (J x)] in
theorem pointLocalBond_of_physical (live bond : Q → Prop)
    (f : ∀ v,Change.Config (Pauli.Local (ports (G x)) (fun _ => D) v) → ℂ)
    (liveMatch : ∀ (u : (W).Point) (a : (W).LabelsAt u.1.1) (j : (W).Positions u.1.1),
      (W).ketAt f u.1.1 a ≠ 0 → live (heads.physicalVisitRequest x u a j))
    (bondMatch : ∀ (u : (W).Point) (a : (W).LabelsAt u.1.1) (c : ℂ)
      (ready : Change.Ready (c • (W).ketAt f u.1.1 a)) (j : (W).Positions u.1.1),
      ready.Bond ⟨u.1.2,u.2.2⟩ j → bond (heads.physicalVisitRequest x u a j))
    {u v : (W).Point} (h : (W).localBond f u v) :
    heads.pointLocalBond live bond x (heads.encodePoint x u) (heads.encodePoint x v) := by
  obtain ⟨a,label,c,ready,j,paired,target⟩ := ((W).localBond_at_point f u v).mp h
  subst v
  have occupied : (W).ketAt f u.1.1 a ≠ 0 := by
    intro zero
    obtain ⟨t,nonzero⟩ := ready.anchor
    simp [zero] at nonzero
  let request := heads.physicalVisitRequest x u a j
  refine ⟨heads.encodePoint_present x u,heads.encodePoint_present x ((W).point u.1.1 a j),
    request.labels,?_⟩
  change (S x).formalVisit request.start request.finish ∧
    visitSource request = (heads.encodePoint x u).2 ∧
    visitTarget request = (heads.encodePoint x ((W).point u.1.1 a j)).2 ∧ live request ∧ bond request
  exact ⟨heads.physicalVisitRequest_local x u a j paired.2.1.symm,
    heads.physicalVisitRequest_source_point x u a j label,
    heads.physicalVisitRequest_target_point x u a j,
    liveMatch u a j occupied,bondMatch u a c ready j paired⟩

omit [(x : X) → Fintype (J x)] in
/-- The numerical witness is decoded into the unique physical hlocal
row before applying the common-place bond test. -/
theorem pointLocalBond_iff_physical (live bond : Q → Prop)
    (f : ∀ v,Change.Config (Pauli.Local (ports (G x)) (fun _ => D) v) → ℂ)
    (hf : (W).Flat f)
    (liveMatch : ∀ (u : (W).Point) (a : (W).LabelsAt u.1.1) (j : (W).Positions u.1.1),
      live (heads.physicalVisitRequest x u a j) ↔ (W).ketAt f u.1.1 a ≠ 0)
    (bondMatch : ∀ (u : (W).Point) (a : (W).LabelsAt u.1.1) (c : ℂ)
      (ready : Change.Ready (c • (W).ketAt f u.1.1 a)) (j : (W).Positions u.1.1),
      bond (heads.physicalVisitRequest x u a j) ↔ ready.Bond ⟨u.1.2,u.2.2⟩ j)
    (reconstruct : ∀ (u v : (W).Point)
      (labels : (S x).I (((S x).formalIncidence (heads.encodePoint x u).1).1) → Fin d),
      let request : Q := ⟨x,(heads.encodePoint x u).1,formalFlip (heads.encodePoint x v).1,labels⟩
      (S x).formalVisit request.start request.finish →
      visitSource request = (heads.encodePoint x u).2 →
      visitTarget request = (heads.encodePoint x v).2 → live request →
      ∃ (a : (W).LabelsAt u.1.1) (j : (W).Positions u.1.1),a u.1.2 = u.2.1 ∧
        (W).point u.1.1 a j = v ∧ request = heads.physicalVisitRequest x u a j)
    (u v : (W).Point) :
    heads.pointLocalBond live bond x (heads.encodePoint x u) (heads.encodePoint x v) ↔ (W).localBond f u v := by
  constructor
  · rintro ⟨_,_,labels,hlocal,source,target,liveReq,bondReq⟩
    obtain ⟨a,j,label,targetPoint,request⟩ := reconstruct u v labels hlocal source target liveReq
    rw [request] at liveReq bondReq
    have occupied := (liveMatch u a j).mp liveReq
    obtain ⟨c,_,ready⟩ := hf.ready u.1.1
    have h := ready a occupied
    have paired := (bondMatch u a (c a) h j).mp bondReq
    exact ((W).localBond_at_point f u v).mpr ⟨a,label,c a,h,j,paired,targetPoint⟩
  · exact heads.pointLocalBond_of_physical x live bond f
      (fun u a j h => (liveMatch u a j).mpr h)
      (fun u a c ready j h => (bondMatch u a c ready j).mpr h)

end Holant.Oracle.Modular.TerminalProjectors
