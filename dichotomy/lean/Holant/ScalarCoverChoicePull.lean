import Holant.ResidueTerminalRouteGuard
import Holant.MachineTerminalJointPull

/-! The selected branch uses the scan and projectors of the input.
The numerical sector frames retain their original row coordinates. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Oracle.Modular
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]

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


variable {Y : Type} {code : Y → Word} (r : Y → X) (hr : Computes code (fun y => enc (r y)))

def TerminalScan.pull
    (s : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model) :
    TerminalScan (G:=fun y => G (r y)) (K:=fun y => K (r y)) (Ω:=fun y => Ω (r y)) (z:=fun y => z (r y))
      (ρ:=fun y => ρ (r y)) (e:=e.pull r) (i₀:=i₀) (enc:=code)
      (fun y => model (r y)) where
  active y := s.active (r y)
  active_range y := s.active_range (r y)
  fieldPages y := s.fieldPages (r y)
  code := s.code.read r hr
  comparison y := s.comparison (r y)

namespace TerminalProjectors

local notation "up" => (fun q : Data.HeadRequest (S ∘ r) =>
  (⟨r q.1,q.2⟩ : Data.HeadRequest S))

include hr in
omit [Fintype D] [Nonempty D] in
theorem pullWire :
    Computes ((Data.wireIndex (S ∘ r)).inspect code)
      (fun q => (Data.wireIndex S).inspect enc (up q)) :=
  (Data.wireIndex S).call
    (hr.read Sigma.fst (Data.wireIndex (S ∘ r)).origin) (Data.wireIndex (S ∘ r)).element

def pull :
    TerminalProjectors (G:=fun y => G (r y)) (K:=fun y => K (r y)) (Ω:=fun y => Ω (r y)) (J:=fun y => J (r y))
      (z:=fun y => z (r y)) (ρ:=fun y => ρ (r y)) (e:=e.pull r) (i₀:=i₀)
      (l:=l.pull r) (enc:=code) (fun y => model (r y))
      (TerminalScan.pull r hr scan) (fun y => θ (r y)) where
  P q := heads.P (up q)
  R q := heads.R (up q)
  tag q := heads.tag (up q)
  pRead j := (heads.pRead j).read up (pullWire (T:=T) (G:=G) (ρ:=ρ) (e:=e)
    (i₀:=i₀) (z:=z) r hr)
  rRead j i := (heads.rRead j i).read up (pullWire (T:=T) (G:=G) (ρ:=ρ) (e:=e)
    (i₀:=i₀) (z:=z) r hr)
  padded q := heads.padded (up q)
  scalar q := heads.scalar (up q)
  matrix q := heads.matrix (up q)
  total q := heads.total (up q)

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)

def pullJoint :
    JointFrame.Aligned d ((Data.wireIndex (S ∘ r)).inspect code)
      ((l.pull r).pull Sigma.fst) (heads.pull r hr).P (heads.pull r hr).guardedSlot :=
  joint.pull up (pullWire (T:=T) (G:=G) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) r hr)

end TerminalProjectors
end Holant.Oracle.Modular
