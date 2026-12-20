import Holant.MachineFibreSeedWord
import Holant.ResidueTerminalVisitBranchBond

/-! The free-axis test examines every equal-size partner in the padded alphabet. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Physical Oracle.Chart Oracle.Chart.Transfer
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
local notation "src" => (fun q : heads.LiveVisit => code q.val)
local notation "node" => (fun q : heads.LiveVisit => ((S q.val.origin).formalIncidence q.val.start).1)
local notation "ports" => (fun q : heads.LiveVisit => (S q.val.origin).pos (node q))
local notation "length" => (fun q : heads.LiveVisit => (ports q).entries.length)
local instance seedBranchAlgebra (x : X) : Algebra (S x).K (J x) := inferInstanceAs (Algebra (K x) (J x))
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
  heads.P heads.guardedSlot)

namespace SeedBranch
open VisitBranch (Axis Letter Config slotShape)

variable (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ))
local notation "Y" => (Input heads joint t)
local notation "r" => (fun q : Y => q.val.val)
local notation "root" => (fun q : Y => q.val.val.val.origin)
local notation "site" => (fun q : Y => ((S (root q)).formalIncidence q.val.val.val.start).1)
local notation "source" => (fun q : Y => code q.val.val.val)
local notation "up" => (fun w : Data.HeadRequest (S ∘ root) => (⟨root w.1,w.2⟩ : Data.HeadRequest S))

omit [(x : X) → Fintype (J x)] in
theorem frameAccess : Computes ((Data.wireIndex (S ∘ root)).inspect source)
    (fun w => (Data.wireIndex S).inspect enc (up w)) :=
  (Data.wireIndex S).call
    ((Data.TerminalAlphabet.visitRequest_origin.read (Subtype.val ∘ r) (.identity _)).read Sigma.fst
      (Data.wireIndex (S ∘ root)).origin)
    (Data.wireIndex (S ∘ root)).element

def nativeKet (q : Y) : Config (D := D) t → J (root q) :=
  @Data.terminalPortNativeKet Y D (Axis (D := D) t) _ (Letter (D := D) t) source
    (fun q => S (root q)) (fun q => J (root q)) (fun _ => inferInstance) (fun _ => inferInstance)
    (l.pull root) d (fun w => heads.P (up w)) (joint.sectors.read up (frameAccess heads joint t)) site
    (fun q => q.val.val.val.labels) (letters heads joint t) q

omit [(x : X) → Fintype (J x)] in
theorem nativeKet_live (q : Y) (live : heads.visitCompressedLive joint q.val.val.val) :
    nativeKet heads joint t q ≠ 0 := by
  have matched := heads.visit_compressed_iff_native_at joint r (.identity _)
    (letters heads joint t) (fun q a => letters_cover heads joint t q a)
  exact (matched q).mp live
variable (i j : Axis (D := D) t) (different : i ≠ j) (align : Letter (D := D) t i ≃ Letter (D := D) t j)

attribute [local instance] VisitBranch.letterNonempty

def shapeBond (q : Y) : Prop :=
  (Matrix.trace (1 : Matrix (Letter (D := D) t i) (Letter (D := D) t i) (J (root q))) ≠ 1) ∧
    OneLine (Matrix.of (Oracle.Chart.Weyl.flattenPair i j different
      (f := nativeKet heads joint t) align q))

omit [(x : X) → Fintype (J x)] in
theorem shape_bond_read (data : Data.InputData enc S)
    (extension : Extension.Indexed enc (Data.order S) l) :
    Tests source (shapeBond heads joint t i j different align) := by
  let origin : Computes source (fun q => enc (root q)) :=
    Data.TerminalAlphabet.visitRequest_origin.read (Subtype.val ∘ r) (.identity _)
  have hp : MatRead source (l.pull root)
      (fun q : Y => (1 : Matrix (Letter (D := D) t i) (Letter (D := D) t i) (J (root q)))) :=
    MatRead.one (extension.field.read root origin) _
  apply heads.visit_native_bond_read_at joint r (.identity _) data extension
    (letters heads joint t) (letters_read heads joint t data) i j different align hp
  exact fun _ => Iff.rfl

def free (q : Y) (i : Axis (D := D) t) : Prop :=
  ∀ (j : Axis (D := D) t) (h : i ≠ j) (a : Letter (D := D) t i ≃ Letter (D := D) t j),
    ¬ shapeBond heads joint t i j h a q

omit [(x : X) → Fintype (J x)] in
theorem free_read (data : Data.InputData enc S)
    (extension : Extension.Indexed enc (Data.order S) l) :
    Tests source (fun q => free heads joint t q i) := by
  classical
  apply Known.all
  intro k
  by_cases h : i = k
  · exact (Known.const source True).iff fun y => ⟨fun _ e => False.elim (e h),fun _ => trivial⟩
  · have test : Tests source (fun y => ∀ a : Letter (D := D) t i ≃ Letter (D := D) t k,
        ¬ shapeBond heads joint t i k h a y) :=
      Known.all fun a => (shape_bond_read heads joint t i k h a data extension).not
    exact test.iff fun y => ⟨fun e _ => e,fun e => e h⟩

end SeedBranch
end Holant.Oracle.Modular.TerminalProjectors
