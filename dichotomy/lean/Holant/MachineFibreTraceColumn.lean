import Holant.ResidueTerminalTraceAt

/-! The numerical column needed by an oriented pure entry. -/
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

local notation "d" => Fintype.card D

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

local notation "Z" => (PureInput heads joint t)
local notation "root" => (fun z : Z => z.val.val.val.val.origin)


private theorem given_column
    {P1 : Type}
    {P2 : Type}
    {P3 : Type}
    {P4 : Type}
    {P5 : ∀ (_ : P2), Prop}
    {P6 : ∀ (_ : P3) (_ : P4), Prop}
    {P7 : ∀ (_ : P1) (_ : P2) (_ : P3), Prop}
    {P8 : ∀ (_ : P1) (_ : P3) (_ : P4), Prop}
    {P9 : Type}
    {P10 : Type}
    {P11 : ∀ (_ : P9) (_ : P10), Prop}
    {P12 : ∀ (_ : P1) (_ : P3) (_ : P9), Prop}
    {P13 : ∀ (_ : P9) (_ : P10), Prop}
    (data : KeyCoordinates P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13) :
    ∃ (column : P9) (back : P10),P11 column back ∧ P13 column back :=
  ⟨data.column,data.back,data.columnInverse,data.keyFormula⟩

private theorem select_column {A : Type} {B : A → Prop} {C : A → Type}
    {E : ∀ a,B a → C a → Type} {P : ∀ a,B a → C a → Prop}
    (cert : ∃ (a : A) (b : B a) (c : C a),Nonempty (E a b c))
    (test : ∀ a b c,E a b c → P a b c) :
    ∃ (a : A) (b : B a) (c : C a),P a b c :=
  cert.elim fun a first => first.elim fun b rest => rest.elim fun c data =>
    data.elim fun sample => ⟨a,b,c,test a b c sample⟩

/-- Retain the native column, its inverse and the transfer for the same oriented endpoints. -/
abbrev TraceInput.columnWitness
    (z : Z) (key : Key d (Fintype.card (D × D)) (J (root z)))
    (cert : TraceInput heads joint large t z key) :=
  select_column cert fun _ _ _ trace => given_column trace

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
