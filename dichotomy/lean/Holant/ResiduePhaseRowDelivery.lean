import Holant.ResiduePhaseRowWitness
import Holant.ResidueTerminalTraceAt
import Holant.ResiduePhaseUnique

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
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := UniformNormalMenus.bookPalette D b M N)
    (E := UniformNormalMenus.bookExclusions D b M N (UniformNormalMenus.coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

namespace VisitBranch
attribute [local instance] VisitBranch.letterNonempty
open Oracle.Transfer UniformNormalMenus

variable [∀ x,Algebra (J x) (Ω x)] [∀ x,IsScalarTower (K x) (J x) (Ω x)]
  (agree : ∀ x,(algebraMap (J x) (Ω x)) = (θ x).toRingHom)
  (book : ∀ x,NormalBook (model x).model)
  (large : ∀ x,(Fintype.card D) ^ 2 < p x)
  (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ))


local notation "box" => Fintype.card (D × D)
local notation "sel" => (fun x => (model x).model.scan.Selection)
local notation "loc" => (fun z => ((S z).formalIncidence))

set_option maxHeartbeats 950000 in
omit [(x : X) → Fintype (J x)] [∀ (x : X), IsScalarTower (K x) (J x) (Ω x)] [(x : X) → Algebra (J x) (Ω x)] in
theorem RowFor.deliver
    (P : ∀ x : X,Key d box (J x) → ∀ v : Fin (G x).vertices,
      (sel x).LabelsAt v → (sel x).Positions v → (sel x).Positions v → Prop)
    (x : X) (v : Fin (G x).vertices) (a : (sel x).LabelsAt v)
    (i j : (sel x).Positions v)
    (key : Key d box (J x))
    (read : RowFor heads P (heads.physicalVisitRequest x ((sel x).point v a i) a j) key) :
    P x key v a i j := by
  let u := (sel x).point v a i
  let q := heads.physicalVisitRequest x u a j
  obtain ⟨b,r,s,labels,source,target',actual⟩ := read
  have eq := (heads.request_labels_heq x v a i j).symm.trans (heq_of_eq labels.symm)
  exact heads.visit_predicate x (P x key) v a i j ((loc x q.start).1) b r s eq source
    ((heads.physicalVisitRequest_exit x u a j).symm.trans target') actual

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
