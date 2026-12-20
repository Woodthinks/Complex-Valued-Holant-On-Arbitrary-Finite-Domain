import Holant.ResidueTerminalVisitLabelsPhysical
import Holant.ResidueTerminalPhysicalBondMatch

/-! Decode a numerical hlocal visit whose two endpoints are actual
physical points back to its unique hlocal physical row and slot. -/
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

private theorem recover_names {V : Type} (A B : V → Type)
    (f : ∀ v,A v → B v) {u v : V} (e : u = v) (a : A u) :
    (e.symm ▸ f v (e ▸ a) : B u) = f u a := by
  subst v
  rfl

private theorem recover_end {V : Type} (A : V → Type) {Y : Type}
    (f : ∀ v,A v → Y) {u v : V} (e : u = v) (a : A v) :
    f u (e.symm ▸ a) = f v a := by
  subst v
  rfl

omit [(x : X) → Fintype (J x)] in
theorem physicalVisitRequest_labels_recover (u : (W).Point)
    (labels : (S x).I (((S x).formalIncidence (heads.encodePoint x u).1).1) → Fin d)
    (sectors : heads.visitPortSectorsLive
      (⟨x,(heads.encodePoint x u).1,(heads.encodePoint x u).1,labels⟩ : Q)) :
    ∃ a : (W).LabelsAt u.1.1,∀ j : (W).Positions u.1.1,
      (heads.physicalVisitRequest x u a j).labels = labels := by
  let base : Q := ⟨x,(heads.encodePoint x u).1,(heads.encodePoint x u).1,labels⟩
  have site : ((S x).formalIncidence base.start).1 = u.1.1 := by
    simp [base,encodePoint,routeFormalEnd_incidence]
  obtain ⟨row,eq⟩ := (heads.visit_sectors_live_iff_physical_row base).mp sectors
  let a : (W).LabelsAt u.1.1 := site ▸ row
  refine ⟨a,?_⟩
  intro j
  exact (recover_names (W).LabelsAt (fun v => (S x).I v → Fin d)
    (fun v b => (heads.localLabels x v b).val) site row).trans eq

omit [(x : X) → Fintype (J x)] in
theorem physicalVisitRequest_recover (u v : (W).Point)
    (labels : (S x).I (((S x).formalIncidence (heads.encodePoint x u).1).1) → Fin d)
    (hlocal : let request : Q := ⟨x,(heads.encodePoint x u).1,formalFlip (heads.encodePoint x v).1,labels⟩
      (S x).formalVisit request.start request.finish)
    (source : let request : Q := ⟨x,(heads.encodePoint x u).1,formalFlip (heads.encodePoint x v).1,labels⟩
      visitSource request = (heads.encodePoint x u).2)
    (target : let request : Q := ⟨x,(heads.encodePoint x u).1,formalFlip (heads.encodePoint x v).1,labels⟩
      visitTarget request = (heads.encodePoint x v).2)
    (sectors : let request : Q := ⟨x,(heads.encodePoint x u).1,formalFlip (heads.encodePoint x v).1,labels⟩
      heads.visitPortSectorsLive request) :
    ∃ (a : (W).LabelsAt u.1.1) (j : (W).Positions u.1.1),a u.1.2 = u.2.1 ∧
      (W).point u.1.1 a j = v ∧
      (⟨x,(heads.encodePoint x u).1,formalFlip (heads.encodePoint x v).1,labels⟩ : Q) =
        heads.physicalVisitRequest x u a j := by
  let request : Q := ⟨x,(heads.encodePoint x u).1,formalFlip (heads.encodePoint x v).1,labels⟩
  have site : ((S x).formalIncidence request.start).1 = u.1.1 := by
    simp [request,encodePoint,routeFormalEnd_incidence]
  have sameSite : u.1.1 = v.1.1 := by
    have h := hlocal.1
    simp [encodePoint,formalFlip,routeFormalEnd_incidence] at h
    exact h
  let row := (heads.visitPhysicalRows request).symm ⟨labels,sectors⟩
  let a : (W).LabelsAt u.1.1 := site ▸ row
  let j : (W).Positions u.1.1 := sameSite.symm ▸ (⟨v.1.2,v.2.2⟩ : (W).Positions v.1.1)
  have endEq : (heads.physicalVisitRequest x u a j).finish = request.finish := by
    exact recover_end (W).Positions (fun v b =>
      formalFlip (routeFormalEnd (model := model) x ⟨⟨v,b.1⟩,b.2⟩))
      sameSite ⟨v.1.2,v.2.2⟩
  have labelsEq : (heads.physicalVisitRequest x u a j).labels = labels := by
    have read := congrArg Subtype.val ((heads.visitPhysicalRows request).apply_symm_apply ⟨labels,sectors⟩)
    exact (recover_names (W).LabelsAt (fun v => (S x).I v → Fin d)
      (fun v b => (heads.localLabels x v b).val) site row).trans read
  have requestEq : request = heads.physicalVisitRequest x u a j := by
    exact congrArg₂ (fun (t : Data.FormalEnd (S x) d)
        (b : (S x).I (((S x).formalIncidence (heads.encodePoint x u).1).1) → Fin d) =>
      (⟨x,(heads.encodePoint x u).1,t,b⟩ : Q)) endEq.symm labelsEq.symm
  have label : a u.1.2 = u.2.1 := by
    apply (heads.routeBlockNames x ⟨u.1,u.2.2⟩).injective
    rw [← heads.physicalVisitRequest_source x u a j,← requestEq]
    exact source
  have targetPoint : (W).point u.1.1 a j = v := by
    apply heads.encodePoint_injective x
    apply Prod.ext
    · rw [← heads.physicalVisitRequest_exit x u a j,endEq]
      simp [request,formalFlip]
      rfl
    · rw [← heads.physicalVisitRequest_target_point x u a j,← requestEq]
      exact target
  exact ⟨a,j,label,targetPoint,requestEq⟩

omit [(x : X) → Fintype (J x)] in
theorem pointLocalBond_iff_physical_compressed
    (joint : JointFrame.Aligned d ((Data.wireIndex S).inspect enc) (l.pull Sigma.fst)
      heads.P heads.guardedSlot)
    (bond : Q → Prop)
    (f : ∀ v,Change.Config (Pauli.Local (ports (G x)) (fun _ => D) v) → ℂ)
    (hf : (W).Flat f)
    (liveMatch : ∀ (u : (W).Point) (a : (W).LabelsAt u.1.1) (j : (W).Positions u.1.1),
      heads.visitCompressedLive joint (heads.physicalVisitRequest x u a j) ↔ (W).ketAt f u.1.1 a ≠ 0)
    (bondMatch : ∀ (u : (W).Point) (a : (W).LabelsAt u.1.1) (c : ℂ)
      (ready : Change.Ready (c • (W).ketAt f u.1.1 a)) (j : (W).Positions u.1.1),
      bond (heads.physicalVisitRequest x u a j) ↔ ready.Bond ⟨u.1.2,u.2.2⟩ j)
    (u v : (W).Point) :
    heads.pointLocalBond (heads.visitCompressedLive joint) bond x
      (heads.encodePoint x u) (heads.encodePoint x v) ↔ (W).localBond f u v := by
  apply heads.pointLocalBond_iff_physical x (heads.visitCompressedLive joint) bond f hf liveMatch bondMatch
  intro u v labels request hlocal source target live
  exact heads.physicalVisitRequest_recover x u v labels hlocal source target
    (heads.visit_compressed_sectors_live joint _ live)

end Holant.Oracle.Modular.TerminalProjectors
