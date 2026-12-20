import Holant.ResidueTerminalActualBond
import Holant.MachineFibreSeedRecognition

/-! A true physical bond would itself give a request rejected by the source test. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Channel.Filtration.Physical
  Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Chart.Weyl Oracle.Tour Oracle.Book
  Descent Many.Restart Pauli Pauli.Sites.Selection Change
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := UniformNormalMenus.bookPalette D b M N)
    (E := UniformNormalMenus.bookExclusions D b M N (UniformNormalMenus.coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

open Oracle.Transfer UniformNormalMenus

variable (book : ∀ x,NormalBook (model x).model) (x : X)
local notation "W" => (model x).model.scan.Selection
local notation "f" => (model x).model.scan.r.updated (model x).model.scan.adjusted (book x).original
local notation "Q" => Data.TerminalAlphabet.VisitRequest S d d
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc
local instance seedPhysicalAlg (x : X) : Algebra (S x).K (J x) := inferInstanceAs (Algebra (K x) (J x))
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩


omit [∀ x,Fintype (J x)] [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)] in
private theorem request_at_source (v : (S x).W) (a : (W).LabelsAt v) (i j : (W).Positions v)
    (s : Data.FormalEnd (S x) d)
    (start : s = routeFormalEnd (model := model) x ⟨⟨v,i.1⟩,i.2⟩)
    (same : ((S x).formalIncidence s).1 = v) :
    (⟨x,s,Data.formalFlip (routeFormalEnd (model := model) x ⟨⟨v,j.1⟩,j.2⟩),
      same.symm ▸ (heads.localLabels x v a).val⟩ : Q) =
      heads.physicalVisitRequest x ((W).point v a i) a j := by
  subst s
  rfl

local notation "site₀" => (fun q : Q => ((S q.origin).formalIncidence q.start).1)
local notation "wire₀" => (fun q : Q => (model q.origin).model.scan.Selection)
local notation "book₀" => (fun q : Q => (model q.origin).model.scan.r.updated
  (model q.origin).model.scan.adjusted (book q.origin).original)


omit [∀ x,Fintype (J x)] [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)] in
theorem position_at_source (q : Q)
    (present : heads.pointPresent q.origin (q.start,visitSource q)) :
    ∃ i : (wire₀ q).Positions (site₀ q),
      q.start = routeFormalEnd (model := model) q.origin ⟨⟨site₀ q,i.1⟩,i.2⟩ := by
  obtain ⟨u,h⟩ := heads.encodePoint_onto_present q.origin (q.start,visitSource q) present
  let p₀ : (wire₀ q).Formal := ⟨u.1,u.2.2⟩
  have first : q.start = routeFormalEnd (model := model) q.origin p₀ := (congrArg Prod.fst h).symm
  have eq : site₀ q = u.1.1 := by
    change ((S q.origin).formalIncidence q.start).1 = _
    rw [first,routeFormalEnd_incidence]
  let i : (wire₀ q).Positions u.1.1 := ⟨u.1.2,u.2.2⟩
  let position := fun (v : Fin (G q.origin).vertices) (r : (wire₀ q).Positions v) =>
    routeFormalEnd (model := model) q.origin ⟨⟨v,r.1⟩,r.2⟩
  exact ⟨eq.symm ▸ i,first.trans (transport_position_value (A := (wire₀ q).Positions) position eq i).symm⟩

omit [∀ x,Fintype (J x)] [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)] in
theorem encodePoint_at_source (q : Q)
    (a : (wire₀ q).LabelsAt (site₀ q)) (labels : (heads.visitPhysicalRows q a).val = q.labels)
    (i : (wire₀ q).Positions (site₀ q))
    (start : q.start = routeFormalEnd (model := model) q.origin ⟨⟨site₀ q,i.1⟩,i.2⟩) :
    heads.encodePoint q.origin ((wire₀ q).point (site₀ q) a i) = (q.start,visitSource q) := by
  let u := (wire₀ q).point (site₀ q) a i
  let t := routeFormalEnd (model := model) q.origin ⟨⟨site₀ q,i.1⟩,i.2⟩
  have eq : (⟨q.origin,q.start,Data.formalFlip t,q.labels⟩ : Q) = heads.physicalVisitRequest q.origin u a i := by
    rw [← labels]
    exact heads.request_at_source q.origin (site₀ q) a i i q.start start rfl
  have value : visitSource (heads.physicalVisitRequest q.origin u a i) = visitSource q := by
    rw [← eq]
    rfl
  exact Prod.ext start.symm ((heads.physicalVisitRequest_source_point q.origin u a i rfl).symm.trans value)

omit [∀ x,Fintype (J x)] in
theorem sourceUnpaired_free (q : Q)
    (a : (wire₀ q).LabelsAt (site₀ q)) (labels : (heads.visitPhysicalRows q a).val = q.labels)
    (i : (wire₀ q).Positions (site₀ q))
    (start : q.start = routeFormalEnd (model := model) q.origin ⟨⟨site₀ q,i.1⟩,i.2⟩)
    (c : ℂ) (ready : Change.Ready (c • (wire₀ q).ketAt (book₀ q) (site₀ q) a))
    (large : d ^ 2 < p q.origin) (unpaired : heads.sourceUnpaired joint q) :
    ready.Free i := by
  intro j paired
  let u := (wire₀ q).point (site₀ q) a i
  let t := routeFormalEnd (model := model) q.origin ⟨⟨site₀ q,j.1⟩,j.2⟩
  have eq : (⟨q.origin,q.start,Data.formalFlip t,q.labels⟩ : Q) = heads.physicalVisitRequest q.origin u a j := by
    rw [← labels]
    exact heads.request_at_source q.origin (site₀ q) a i j q.start start rfl
  have blocked := unpaired t
  dsimp only at blocked
  rw [eq] at blocked
  have different := Ne.symm paired.2.1
  have hit := heads.physicalVisitRequest_active q.origin u a j rfl different
  have hv := hit.1
  rw [← eq] at hv
  exact blocked hv ⟨heads.physicalVisitRequest_live q.origin u a j,hit,
    (heads.physicalVisitRequest_bond_match joint book q.origin u a c ready j large).mpr paired⟩

end Holant.Oracle.Modular.TerminalProjectors
