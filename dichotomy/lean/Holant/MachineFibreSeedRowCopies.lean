import Holant.MachineFibreSeedRows

/-! Every formal seed has an occupied free occurrence in the physical row. -/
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

variable (book : ∀ x,NormalBook (model x).model)
local notation "Q" => Data.TerminalAlphabet.VisitRequest S d d
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc
local instance seedCopiesPhysicalAlg (x : X) : Algebra (S x).K (J x) := inferInstanceAs (Algebra (K x) (J x))
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩


local notation "req₀" => (fun t (q : SeedBranch.Input heads joint t) => q.val.val.val)
local notation "base₀" => (fun t (q : SeedBranch.Input heads joint t) => (req₀ t q).origin)
local notation "site₀" => (fun t (q : SeedBranch.Input heads joint t) =>
  ((S (base₀ t q)).formalIncidence (req₀ t q).start).1)
local notation "wire₀" => (fun t (q : SeedBranch.Input heads joint t) =>
  (model (base₀ t q)).model.scan.Selection)
local notation "normal₀" => (fun t (q : SeedBranch.Input heads joint t) => (model (base₀ t q)).model)

def SeedRowCopies : Prop :=
  ∀ t (q : SeedBranch.Input heads joint t)
    (a : (wire₀ t q).LabelsAt (site₀ t q)),
    (heads.visitPhysicalRows (req₀ t q) a).val = (req₀ t q).labels →
    heads.visitCompressedLive joint (req₀ t q) →
    ∀ i : (wire₀ t q).Positions (site₀ t q),
      (req₀ t q).start = routeFormalEnd (model := model) (base₀ t q) ⟨⟨site₀ t q,i.1⟩,i.2⟩ →
    ∀ R₀ : Pauli.Sites.Selection.Plan.Viewed.Block (A := (normal₀ t q).scan.diagonal)
        (F := (normal₀ t q).placement.slots)
        (f := (normal₀ t q).scan.r.updated (normal₀ t q).scan.adjusted (book (base₀ t q)).original)
        (site₀ t q) a,
      R₀.ready.Free i →
      heads.pointLabelsExist (base₀ t q) (heads.encodePoint (base₀ t q) ((wire₀ t q).point (site₀ t q) a i))

omit [∀ x,Fintype (J x)] in
theorem seed_exist_on_free_row (large : ∀ x,d ^ 2 < p x)
    (copies : heads.SeedRowCopies joint book)
    (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (q : SeedBranch.Input heads joint t)
    (live : heads.visitCompressedLive joint (req₀ t q))
    (unpaired : heads.sourceUnpaired joint (req₀ t q)) :
    heads.pointLabelsExist (base₀ t q) ((req₀ t q).start,visitSource (req₀ t q)) := by
  let req := req₀ t q
  let x := base₀ t q
  let v := site₀ t q
  let W := wire₀ t q
  obtain ⟨a,labels⟩ := (heads.visit_sectors_live_iff_physical_row req).mp q.val.val.property
  obtain ⟨i,start⟩ := heads.position_at_source req q.val.property
  let f := (model x).model.scan.r.updated (model x).model.scan.adjusted (book x).original
  let occ : Pauli.Sites.Selection.Plan.Viewed.Occupied W f v :=
    ⟨a,(heads.visit_compressed_live_iff_physical joint book req a labels).mp live⟩
  let block : Pauli.Sites.Selection.Plan.Viewed.Block (A := (model x).model.scan.diagonal)
      (F := (model x).model.placement.slots) (f := f) v a := (book x).physicalBlock v occ
  let rowNE : ∀ z,Nonempty (W.Row v a z) := fun z => (W.grids v z.1).live (a z.1) z.2
  let rowEq : ∀ z,DecidableEq (W.Row v a z) := fun z => (W.grids v z.1).eq (a z.1) z.2
  let rowFin : ∀ z,Fintype (W.Row v a z) := fun z => (W.grids v z.1).dim (a z.1) z.2
  have br := @Change.CutProfile.ready (W.Positions v) D _ _ (W.Row v a) rowFin rowEq rowNE _ _ _ block
  have free := heads.sourceUnpaired_free joint book req a labels i start _ br (large x) unpaired
  have result := copies t q a labels live i start block free
  rw [heads.encodePoint_at_source req a labels i start] at result
  exact result

omit [∀ x,Fintype (J x)] in
theorem seed_labels_exist_of_rows (large : ∀ x,d ^ 2 < p x)
    (copies : heads.SeedRowCopies joint book) : heads.SeedLabelsExist joint := by
  intro x p₀ seed
  obtain ⟨present,labels,linked,live,alone⟩ := seed
  let req : Q := ⟨x,p₀.1,p₀.1,labels⟩
  have eq : (req.start,visitSource req) = p₀ := Prod.ext rfl linked
  have hp : heads.pointPresent x (req.start,visitSource req) := by rw [eq]; exact present
  let y : heads.SourceLiveVisit := ⟨⟨req,heads.visit_compressed_sectors_live joint req live⟩,hp⟩
  let t := heads.seedFullShape joint y
  let q : SeedBranch.Input heads joint t := ⟨y,rfl⟩
  have result : heads.pointLabelsExist x (req.start,visitSource req) :=
    heads.seed_exist_on_free_row joint book large copies t q live alone
  rw [eq] at result
  exact result

end Holant.Oracle.Modular.TerminalProjectors
