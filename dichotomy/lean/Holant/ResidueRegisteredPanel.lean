import Holant.ScalarCoverPointPanel
import Holant.ResidueRegisteredDensePacket
import Holant.MachineRegisteredDirectMarginal

/-! A registered query is addressed by a physical head, a slot and a
sector. Recover its order once and pull it back along every visit. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1250000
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


open Channel Channel.Filtration.Physical Oracle.Chart.JointFrame Oracle.Chart.Transfer Oracle.Chart.Weyl
local notation "Head" => Data.HeadRequest S
local notation "source₀" => (Data.wireIndex S).inspect enc



abbrev MarkedHead := {w : Head × Fin d × Fin d // heads.PointMarked w.1 w.2.1 w.2.2}

def markedCode (w : heads.MarkedHead) : Word :=
  Encoding.push (source₀ w.val.1) (Encoding.push (Encoding.unary w.val.2.1.val) (Encoding.unary w.val.2.2.val))

abbrev markedWidth (w : heads.MarkedHead) : ℕ :=
  heads.pointCount w.val.1.1 w.val.1.2 w.val.2.1 w.val.2.2

def markedSector (w : heads.MarkedHead) : Cut.Used (heads.P w.val.1) :=
  ⟨w.val.2.2,w.property.choose⟩

local notation "origin" => (fun w : heads.MarkedHead => w.val.1.1)

omit [∀ x,Fintype (J x)] in
theorem markedCode_origin : Computes heads.markedCode (fun w => enc (origin w)) :=
  ((Data.wireIndex S).origin (enc := enc)).read (fun w : heads.MarkedHead => w.val.1)
    (Builds.first (fun w : heads.MarkedHead => source₀ w.val.1) (fun w =>
      Encoding.push (Encoding.unary w.val.2.1.val) (Encoding.unary w.val.2.2.val)))

theorem markedPanel_of_copies
    (extension : Extension.Indexed enc e l)
    (degree : ∀ x,(d ^ 2).factorial ∣ Module.finrank (K x) (J x))
    {A : ∀ w : heads.MarkedHead,Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) (K (origin w))}
    (readA : MatRead heads.markedCode (e.pull origin) A)
    {Q : ∀ w : heads.MarkedHead,Fin (heads.markedWidth w) → Relay.Label D (Ω (origin w))}
    (cut : ∀ w,Cut (Q w))
    (copy : ∀ w,(algebraMap (K (origin w)) (Ω (origin w))).mapMatrix (A w) = Cut.copy (Q w))
    (correct : ∀ w i (N : Relay.Label D (J (origin w))),
      (θ (origin w)).toRingHom.mapMatrix N = Q w i →
      heads.pointHolds w.val.1 w.val.2.1 (heads.markedSector w) i N) :
    Nonempty heads.MarkedPointPanel := by
  obtain ⟨order,line,matchLine,readLine⟩ :=
    Cut.recover_numbered_copy (extension.read origin heads.markedCode_origin)
      (fun w => θ (origin w)) heads.markedWidth
      (fun w => heads.pointCount_bound w.val.1.1 w.val.1.2 w.val.2.1 w.val.2.2)
      (fun w => degree (origin w)) readA cut copy
  let perm (x : X) (c : (S x).C) (t j : Fin d) : Equiv.Perm (Fin (heads.pointCount x c t j)) :=
    if h : heads.PointMarked ⟨x,c⟩ t j then order ⟨(⟨x,c⟩,t,j),h⟩ else Equiv.refl _
  refine ⟨⟨perm,fun q t j h i => line ⟨(q,t,j.val),h⟩ i,?_,?_⟩⟩
  · intro q t j h i
    rcases q with ⟨x,c⟩
    dsimp only [perm]
    rw [dite_eq_left h]
    exact correct ⟨(⟨x,c⟩,t,j.val),h⟩ _ _ (matchLine ⟨(⟨x,c⟩,t,j.val),h⟩ i)
  · intro Y code r t j h i hr hj hi
    let ask : Y → heads.MarkedHead := fun y => ⟨(r y,t,(j y).val),h y⟩
    have query : Computes code (fun y => heads.markedCode (ask y)) :=
      hr.field ((Builds.const code (Encoding.unary t.val)).field (hj.number Fin.val))
    exact readLine ask i query hi

end Holant.Oracle.Modular.TerminalProjectors
