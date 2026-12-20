import Holant.MachineFibreLineTransport
import Holant.MachineFibreLineSearch

/-! Reachability lifts the entire line packet. A return to the same head therefore preserves every numerical line, allowing a permutation within the packet. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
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

open Oracle.Propagation
local notation "origin" => (fun w : heads.MarkedHead => w.val.1.1)
local notation "index₀" => (Data.terminalPointIndex («S» := S) (a := d) (b := d))
local notation "point₀" => (Data.TerminalPoint S d d)
local notation "label₀" => (fun x => Relay.Label D (J x))

open Oracle.Transfer
local notation "visit₀" => Data.TerminalAlphabet.VisitRequest S d d
local notation "encoded₀" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc
variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
    (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint),
    Oracle.Transfer.Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))
local notation "live₀" => (heads.visitCompressedLive joint)
local notation "bond₀" => (heads.visitNumericalBond joint)
local notation "seed₀" => (heads.pointFreeSeed live₀ bond₀)
local notation "step₀" => (heads.pointStep live₀ bond₀)
local notation "chosen₀" => (heads.VisitPure live₀ bond₀)
local notation "active₀" => (fun u : visit₀ => heads.visitOccupied live₀ u ∧ bond₀ u)
local notation "num₀" => Pauli.Sites.Selection.matrixAlphabet D
local notation "keys₀" => Keys (fun u : chosen₀ => encoded₀ u.val)
    (l.pull (fun u => u.val.origin)) selected

local notation "reach₀" => (fun x => Oracle.Propagation.closure (seed₀ x) (step₀ x))

omit [(x : X) → Fintype (J x)] in
theorem labelsExist_of_reach (seeds : heads.SeedLabelsExist joint)
    (valid : heads.LocalLineTransport joint selected)
    (x : X) (b : point₀ x) (hb : reach₀ x b) :
    ∀ j,∃ M,heads.lineAt x b j M := by
  have all : reach₀ x b ∧ ∀ j,∃ M,heads.lineAt x b j M := by
    apply (Oracle.Propagation.universal (seed₀ x) (step₀ x) b).mp hb
      (fun a => reach₀ x a ∧ ∀ i,∃ M,heads.lineAt x a i M)
    constructor
    · intro a h
      refine ⟨(closed (seed₀ x) (step₀ x)).1 a h,?_⟩
      intro i
      obtain ⟨M,g⟩ := seeds x a h h.1.1 i
      exact ⟨M,h.1.1,g⟩
    · rintro a c ⟨ha,known⟩ e
      refine ⟨(closed (seed₀ x) (step₀ x)).2 a c ha e,?_⟩
      obtain ⟨g,t⟩ := heads.transport_of_pointStep joint selected x a c e
      intro j
      obtain ⟨i,moves⟩ := (heads.covers_of_transport joint selected valid x a c ha g t).2 j
      obtain ⟨M,hm⟩ := known i
      exact ⟨g M,moves M hm⟩
  exact all.2

omit [(x : X) → Fintype (J x)] in
theorem lineLift (seeds : heads.SeedLabelsExist joint)
    (valid : heads.LocalLineTransport joint selected) (x : X) :
    Lift (seed₀ x) (step₀ x) (fun z => seed₀ x z.1 ∧ heads.pointLabel x z.1 z.2)
      (heads.lineLink joint selected x) (heads.pointLabel x) := by
  refine ⟨fun _ _ => Iff.rfl,?_,?_⟩
  · rintro a b P Q h ⟨nz,i,live⟩ edge
    refine ⟨heads.lineLink_step joint selected x a b P Q edge,?_⟩
    obtain ⟨g,t,rfl⟩ := (heads.lineLink_iff joint selected x a b P Q).mp edge
    obtain ⟨j,moves⟩ := (heads.covers_of_transport joint selected valid x a b h g t).1 i
    obtain ⟨nz',ok⟩ := moves P ⟨nz,live⟩
    exact ⟨nz',j,ok⟩
  · rintro a b h e Q ⟨nz,j,live⟩
    obtain ⟨g,t⟩ := heads.transport_of_pointStep joint selected x a b e
    obtain ⟨i,moves⟩ := (heads.covers_of_transport joint selected valid x a b h g t).2 j
    obtain ⟨P,ok⟩ := heads.labelsExist_of_reach joint selected seeds valid x a h i
    have eq := heads.lineAt_unique x b j (g P) Q (moves P ok) ⟨nz,live⟩
    obtain ⟨nz',hit⟩ := ok
    exact ⟨P,⟨nz',i,hit⟩,(heads.lineLink_iff joint selected x a b P Q).mpr ⟨g,t,eq⟩⟩

end Holant.Oracle.Modular.TerminalProjectors
