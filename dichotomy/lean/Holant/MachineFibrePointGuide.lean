import Holant.ResidueTerminalPointBond
import Holant.MachineGuideEnumerate

/-! The representative tests point bonds on the full formal book.
The local row is existentially quantified inside the point query. -/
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

variable (live bond : (Data.TerminalAlphabet.VisitRequest (terminalData T G ρ e i₀ z) (Fintype.card D) (Fintype.card D)) → Prop)


local notation "station" => (fun x => Station ((S x).formalSize d) d)

def pointRule (x : X) (s t : station x) : Prop :=
  heads.pointLocalBond live bond x s (Data.formalFlip t.1,t.2)

def pointGuide (x : X) : Guide ((S x).formalSize d) d :=
  Guide.select (fun s t => decide (heads.pointRule live bond x s t))

omit [(x : X) → Fintype (J x)] in
theorem point_representative (x : X) :
    (heads.pointGuide live bond x).Representative (heads.pointRule live bond x) := by
  have rep := Guide.select_representative (fun s t => decide (heads.pointRule live bond x s t))
  simp only [decide_eq_true_eq] at rep
  exact rep
omit [(x : X) → Fintype (J x)] in

theorem point_guided (data : Data.InputData enc S) (ops : l.RingOps false (fun _ => True) enc)
    {m : ℕ} (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (liveRead : Tests code live) (bondRead : Tests code bond) :
    Guided enc (heads.pointGuide live bond) := by
  apply Guide.select_guided (data.formal_size d)
  intro Y src r s t hr left right
  have ends : Tape src (fun _ => endCode) (fun y => Data.formalFlip (t y).1) :=
    right.fst.fst.of_pair (Tape.of_bool (right.fst.snd.bool.map Bool.not))
  exact (heads.point_local_bond_read live bond data ops arity liveRead bondRead r s
    (fun y => (Data.formalFlip (t y).1,(t y).2)) hr left.fst left.snd ends right.snd).decide

end Holant.Oracle.Modular.TerminalProjectors
