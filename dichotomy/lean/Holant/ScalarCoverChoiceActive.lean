import Holant.ScalarCoverChoicePull
import Holant.ResidueTerminalChoiceBranch

/-! Restricting the physical frame to the occupied choices keeps
each original projector, slot and row unchanged. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]

  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=L) (E:=E) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩


variable {w : ℕ} (bound : Fintype.card D ≤ w)
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)

local notation "Q" => Data.TerminalAlphabet.Queries heads.P bound
local notation "A" => {q : Q // heads.choiceOccupied bound joint q}
local notation "code" => (fun q : A => Data.TerminalAlphabet.choiceCode (enc:=enc) heads.P bound q.val)
local notation "base" => (fun q : A => q.val.1)
local notation "pick" => (fun q : A => Data.TerminalAlphabet.chosen heads.P bound q.val)
local notation "actual₀" => (fun q : A => Data.TerminalAlphabet.chosen_live heads.P bound q.val)


omit [∀ x,Fintype (J x)] in
theorem activeOrigin : Computes code (fun q => enc (base q)) :=
  (Builds.first _ _ : Computes (Data.TerminalAlphabet.choiceCode (enc:=enc) heads.P bound)
    (fun q : Q => enc q.1)).read Subtype.val (.identity _)

abbrev activeProjectors := heads.pull base (heads.activeOrigin bound joint)

abbrev activeJoint := heads.pullJoint base (heads.activeOrigin bound joint) joint

local notation "proj₀" => (heads.activeProjectors bound joint)
local notation "joint₀" => (heads.activeJoint bound joint)


local instance activeAlg (q : A) : Algebra (S (base q)).K (J (base q)) :=
  inferInstanceAs (Algebra (K (base q)) (J (base q)))

omit [∀ x,Fintype (J x)] in
theorem activeChoiceLive (q : A) :
    @Data.terminalChoiceLive A D _ code (S ∘ base) (fun q => J (base q))
      (fun _ => inferInstance) (activeAlg heads bound joint)
      (l.pull base) d (proj₀).P (joint₀).sectors pick q :=
  q.property

omit [∀ x,Fintype (J x)] in
theorem active_read (data : Data.InputData enc S) (ops : l.RingOps false (fun _ => True) enc) :
    Book.Read code (fun q => Book.functions (S (base q)).wires
      (fun _ => Book.fixed (Fin d))) pick :=
  (Data.TerminalAlphabet.chosen_row heads.P bound data ops heads.pRead).read
    Subtype.val (.identity _)

end Holant.Oracle.Modular.TerminalProjectors
