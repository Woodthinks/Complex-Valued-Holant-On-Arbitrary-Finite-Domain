import Holant.ResidueTerminalLocalLabels
import Holant.ResidueTerminalVisitQuery
import Holant.ResidueTerminalVisitLive
import Holant.MachineTerminalPortJointWord

/-! Physical local block labels and the live numerical visit rows are
the same finite set, including distinct incidences of a loop. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Data Channel.Filtration.Physical Oracle.Chart
  Oracle.Tour Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F}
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

local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

/-- Decode all selected sectors at the source vertex of a visit. -/
def visitPhysicalRows (q : Q) :
    (model q.origin).model.scan.Selection.LabelsAt (((S q.origin).formalIncidence q.start).1) ≃
      {a : (S q.origin).I (((S q.origin).formalIncidence q.start).1) → Fin d //
        ∀ i,heads.P ⟨q.origin,edge (S q.origin).pin
          (((S q.origin).formalIncidence q.start).1) i⟩ (a i) ≠ 0} := by
  exact heads.localLabels q.origin (((S q.origin).formalIncidence q.start).1)

omit [(x : X) → Fintype (J x)] in
theorem visit_sectors_live_iff_physical_row (q : Q) :
    heads.visitPortSectorsLive q ↔
      ∃ a : (model q.origin).model.scan.Selection.LabelsAt
          (((S q.origin).formalIncidence q.start).1),
        (heads.visitPhysicalRows q a).val = q.labels := by
  constructor
  · intro live
    let a := (heads.visitPhysicalRows q).symm ⟨q.labels,live⟩
    exact ⟨a,congrArg Subtype.val ((heads.visitPhysicalRows q).apply_symm_apply ⟨q.labels,live⟩)⟩
  · rintro ⟨a,row⟩
    intro i
    rw [← row]
    exact (heads.visitPhysicalRows q a).property i

omit [(x : X) → Fintype (J x)] in
theorem visit_physical_row_unique (q : Q)
    (a b : (model q.origin).model.scan.Selection.LabelsAt
      (((S q.origin).formalIncidence q.start).1))
    (same : (heads.visitPhysicalRows q a).val = (heads.visitPhysicalRows q b).val) : a = b := by
  apply (heads.visitPhysicalRows q).injective
  exact Subtype.ext same

omit [(x : X) → Fintype (J x)] in
/-- A nonzero compressed local tensor uses an actual terminal block on
every incidence. -/
theorem visit_compressed_sectors_live
    (joint : JointFrame.Aligned d ((Data.wireIndex S).inspect enc) (l.pull Sigma.fst)
      heads.P heads.guardedSlot) (q : Q) (live : heads.visitCompressedLive joint q) :
    heads.visitPortSectorsLive q := by
  obtain ⟨word,nonzero⟩ := live
  intro i dead
  apply nonzero
  unfold visitCompressedEntry
  let root := fun q : Q => q.origin
  let site := fun q : Q => ((S q.origin).formalIncidence q.start).1
  let up := fun w : Data.HeadRequest (S ∘ root) => (⟨w.1.origin,w.2⟩ : Data.HeadRequest S)
  let frame := joint.sectors.read up heads.visitAllPortAccess
  have hu := frame.paddedU_zero_of_sector_zero
    ⟨q,edge (S q.origin).pin (site q) i⟩ (q.labels i) dead
  have hv := frame.paddedV_zero_of_sector_zero
    ⟨q,edge (S q.origin).pin (site q) i⟩ (q.labels i) dead
  apply Finset.sum_eq_zero
  intro t ht
  have productZero : (∏ j,if dual (S q.origin).pin (site q) j then
      frame.paddedU ⟨q,edge (S q.origin).pin (site q) j⟩ (q.labels j) (t j) (word j)
    else frame.paddedV ⟨q,edge (S q.origin).pin (site q) j⟩ (q.labels j) (word j) (t j)) = (0 : J q.origin) := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    split <;> simp [hu,hv]
  rw [productZero,zero_mul]

omit [(x : X) → Fintype (J x)] in
theorem visit_compressed_physical_row
    (joint : JointFrame.Aligned d ((Data.wireIndex S).inspect enc) (l.pull Sigma.fst)
      heads.P heads.guardedSlot) (q : Q) (live : heads.visitCompressedLive joint q) :
    ∃ a : (model q.origin).model.scan.Selection.LabelsAt
        (((S q.origin).formalIncidence q.start).1),
      (heads.visitPhysicalRows q a).val = q.labels :=
  (heads.visit_sectors_live_iff_physical_row q).mp
    (heads.visit_compressed_sectors_live joint q live)

omit [(x : X) → Fintype (J x)] in
/-- The compressed tensor is attached to the vertex and its whole row;
changing the requested exit cannot change whether that row is occupied. -/
theorem visit_compressed_finish
    (joint : JointFrame.Aligned d ((Data.wireIndex S).inspect enc) (l.pull Sigma.fst)
      heads.P heads.guardedSlot) (q : Q) (finish : End ((S q.origin).formalSize d)) :
    heads.visitCompressedLive joint ⟨q.origin,q.start,finish,q.labels⟩ ↔
      heads.visitCompressedLive joint q := by
  rfl

variable (x : X)
local notation "W" => (model x).model.scan.Selection

/-- The visit with a prescribed physical source, row and target slot.
The two incidences are kept separate even when they belong to one wire. -/
def physicalVisitRequest (u : (W).Point) (a : (W).LabelsAt u.1.1)
    (j : (W).Positions u.1.1) : Q := by
  let s := routeFormalEnd (model := model) x ⟨u.1,u.2.2⟩
  let t := routeFormalEnd (model := model) x ⟨⟨u.1.1,j.1⟩,j.2⟩
  have site : ((S x).formalIncidence s).1 = u.1.1 := by
    dsimp [s]
    rw [routeFormalEnd_incidence]
  refine ⟨x,s,formalFlip t,?_⟩
  exact site.symm ▸ (heads.localLabels x u.1.1 a).val

private theorem label_transport {V : Type} {I : V → Type} {b : ℕ}
    (s : Σ v, I v) (u : V) (i : I u) (hs : s = ⟨u,i⟩) (hv : s.1 = u)
    (row : I u → Fin b) :
    (hv.symm ▸ row : I s.1 → Fin b) s.2 = row i := by
  subst s
  rfl

private theorem label_at_exit {V : Type} {I : V → Type} {b : ℕ} [NeZero b]
    (v : V) (t : Σ v, I v) (u : V) (i : I u) (ht : t = ⟨u,i⟩) (hv : v = u)
    (row : I u → Fin b) :
    (if same : t.1 = v then (hv.symm ▸ row : I v → Fin b) (same ▸ t.2) else 0) = row i := by
  subst t
  subst v
  simp

private theorem transported_row_live {V : Type} {I : V → Type} {b : ℕ}
    (P : ∀ v, I v → Fin b → Prop) (v u : V) (hv : v = u) (row : I u → Fin b)
    (live : ∀ i, P u i (row i)) : ∀ i, P v i ((hv.symm ▸ row : I v → Fin b) i) := by
  subst v
  exact live

omit [(x : X) → Fintype (J x)] in
theorem physicalVisitRequest_source (u : (W).Point) (a : (W).LabelsAt u.1.1)
    (j : (W).Positions u.1.1) :
    visitSource (heads.physicalVisitRequest x u a j) =
      heads.routeBlockNames x ⟨u.1,u.2.2⟩ (a u.1.2) := by
  exact label_transport (I := (S x).I) _ u.1.1 u.1.2
    (routeFormalEnd_incidence (model := model) x ⟨u.1,u.2.2⟩)
    (congrArg Sigma.fst (routeFormalEnd_incidence (model := model) x ⟨u.1,u.2.2⟩))
    (heads.localLabels x u.1.1 a).val

omit [(x : X) → Fintype (J x)] in
theorem physicalVisitRequest_target (u : (W).Point) (a : (W).LabelsAt u.1.1)
    (j : (W).Positions u.1.1) :
    visitTarget (heads.physicalVisitRequest x u a j) =
      heads.routeBlockNames x ⟨⟨u.1.1,j.1⟩,j.2⟩ (a j.1) := by
  let t := routeFormalEnd (model := model) x ⟨⟨u.1.1,j.1⟩,j.2⟩
  have ht : (S x).formalIncidence (formalFlip (formalFlip t)) = ⟨u.1.1,j.1⟩ := by
    rw [show formalFlip (formalFlip t) = t by simp [formalFlip]]
    exact routeFormalEnd_incidence (model := model) x ⟨⟨u.1.1,j.1⟩,j.2⟩
  exact label_at_exit (I := (S x).I) _ _ u.1.1 j.1 ht
    (congrArg Sigma.fst (routeFormalEnd_incidence (model := model) x ⟨u.1,u.2.2⟩))
    (heads.localLabels x u.1.1 a).val

omit [(x : X) → Fintype (J x)] in
theorem physicalVisitRequest_start (u : (W).Point) (a : (W).LabelsAt u.1.1)
    (j : (W).Positions u.1.1) :
    (heads.physicalVisitRequest x u a j).start = (heads.encodePoint x u).1 := rfl

omit [(x : X) → Fintype (J x)] in
theorem physicalVisitRequest_exit (u : (W).Point) (a : (W).LabelsAt u.1.1)
    (j : (W).Positions u.1.1) :
    formalFlip (heads.physicalVisitRequest x u a j).finish =
      (heads.encodePoint x ((W).point u.1.1 a j)).1 := by
  simp [physicalVisitRequest,formalFlip,encodePoint,Pauli.Sites.Selection.point]

omit [(x : X) → Fintype (J x)] in
theorem physicalVisitRequest_source_point (u : (W).Point) (a : (W).LabelsAt u.1.1)
    (j : (W).Positions u.1.1) (source : a u.1.2 = u.2.1) :
    visitSource (heads.physicalVisitRequest x u a j) = (heads.encodePoint x u).2 := by
  rw [heads.physicalVisitRequest_source,source]
  rfl

omit [(x : X) → Fintype (J x)] in
theorem physicalVisitRequest_target_point (u : (W).Point) (a : (W).LabelsAt u.1.1)
    (j : (W).Positions u.1.1) :
    visitTarget (heads.physicalVisitRequest x u a j) =
      (heads.encodePoint x ((W).point u.1.1 a j)).2 := by
  rw [heads.physicalVisitRequest_target]
  rfl

omit [(x : X) → Fintype (J x)] in
theorem physicalVisitRequest_live (u : (W).Point) (a : (W).LabelsAt u.1.1)
    (j : (W).Positions u.1.1) : heads.visitPortSectorsLive (heads.physicalVisitRequest x u a j) := by
  exact transported_row_live (I := (S x).I)
    (fun v i j => heads.P ⟨x,edge (S x).pin v i⟩ j ≠ 0) _ u.1.1
    (congrArg Sigma.fst (routeFormalEnd_incidence (model := model) x ⟨u.1,u.2.2⟩))
    (heads.localLabels x u.1.1 a).val (heads.localLabels x u.1.1 a).property

omit [(x : X) → Fintype (J x)] in
theorem physicalVisitRequest_local (u : (W).Point) (a : (W).LabelsAt u.1.1)
    (j : (W).Positions u.1.1) (different : (⟨u.1.2,u.2.2⟩ : (W).Positions u.1.1) ≠ j) :
    (S x).formalVisit (heads.physicalVisitRequest x u a j).start
      (heads.physicalVisitRequest x u a j).finish := by
  constructor
  · simp [physicalVisitRequest,formalFlip,routeFormalEnd_incidence]
  · intro equal
    apply different
    have eq := routeFormalEnd_injective (model := model) x (by
      simpa [physicalVisitRequest,formalFlip] using equal)
    have hp : u.1.2 = j.1 := eq_of_heq (Sigma.mk.inj (Sigma.mk.inj eq).1).2
    exact Sigma.ext hp (Sigma.mk.inj eq).2

end Holant.Oracle.Modular.TerminalProjectors
