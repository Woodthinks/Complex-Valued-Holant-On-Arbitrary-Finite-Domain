import Holant.MachineFibreCarrierDigits
import Holant.MachineFibreSiteDigits
import Holant.ResidueTerminalVisitBranchBond

/-! The active visit indexes every digit in its own physical incidence order. -/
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
local notation "ports₀" => (fun q : heads.LiveVisit => (S q.val.origin).pos (node q))
local notation "length" => (fun q : heads.LiveVisit => (ports₀ q).entries.length)
local instance branchVisitDigitsAlgebra (x : X) : Algebra (S x).K (J x) := inferInstanceAs (Algebra (K x) (J x))
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
  heads.P heads.guardedSlot)

namespace VisitBranch

variable (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ))
local notation "Y" => (Input heads joint t)
local notation "r" => (fun q : Y => q.val.val)
local notation "root" => (fun q : Y => q.val.val.val.origin)
local notation "site" => (fun q : Y => ((S (root q)).formalIncidence q.val.val.val.start).1)
local notation "source" => (fun q : Y => code q.val.val.val)
local notation "up" => (fun w : Data.HeadRequest (S ∘ root) => (⟨root w.1,w.2⟩ : Data.HeadRequest S))


local notation "lbl" => (fun y : Y => y.val.val.val.labels)
local notation "head₀" => (fun y : Y => heads.visitPortHead (r y))

def visitDigit (y : Y) (u : Config (D:=D) t) : Data.FormalEnd (S (root y)) d → ℕ :=
  (S (root y)).portDigit (site y) (portEquiv heads joint t y) (fun i => (u i).val)

omit [∀ x,Fintype (J x)] in
theorem visit_carrier_digits (y : Y) (u : Config (D:=D) t) :
    ∃ a : ∀ i,SectorCarrier (joint.sectors.size (head₀ y i) (lbl y i)),
      letters heads joint t y u =
        (fun i => joint.sectors.padLetter (head₀ y i) (lbl y i) (a i)) ∧
      ∀ e i,(S (root y)).formalIncidence e = ⟨site y,i⟩ →
        (((joint.books (lbl y i)).letters ⟨head₀ y i,(r y).property i⟩ (a i))
          ((S (root y)).formalSlot e)).val = visitDigit heads joint t y u e := by
  obtain ⟨a,digit,entries⟩ := joint.dynamic_carrier_digits (head₀ y) (lbl y)
    (r y).property (word heads joint t y u) (shape_at_port heads joint t y)
  refine ⟨a,funext digit,?_⟩
  intro e i hit
  exact (entries i ((S (root y)).formalSlot e)).trans
    ((S (root y)).portDigit_at (site y) (portEquiv heads joint t y) (fun j => (u j).val) e i hit).symm


end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
