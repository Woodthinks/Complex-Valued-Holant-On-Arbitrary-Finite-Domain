import Holant.MachineFibreLineNames
import Holant.MachineFibreLineLink

/-! A transport acts on the whole packet. No coherence of its numbering around closed walks is needed. -/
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

def CoversLines (x : X) (a b : point₀ x) (T : label₀ x → label₀ x) : Prop :=
  (∀ i,∃ j,∀ M,heads.lineAt x a i M → heads.lineAt x b j (T M)) ∧
  (∀ j,∃ i,∀ M,heads.lineAt x a i M → heads.lineAt x b j (T M))

def LocalLineTransport : Prop :=
  ∀ (x : X) (a b : point₀ x),reach₀ x a → heads.pointPresent x a → heads.pointPresent x b →
    ∀ labels : (S x).I (((S x).formalIncidence a.1).1) → Fin d,
      let u : visit₀ := ⟨x,a.1,Data.formalFlip b.1,labels⟩
      visitSource u = a.2 → visitTarget u = b.2 → ∀ h : active₀ u,
        heads.CoversLines x a b (lineAction num₀ u.start.2 u.finish.2 (selected ⟨u,h⟩).2.2)

def Transports (x : X) (a b : point₀ x) (g : label₀ x → label₀ x) : Prop :=
  (heads.pointAcross x a b ∧ g = id) ∨
  (heads.pointPresent x a ∧ heads.pointPresent x b ∧
    ∃ labels : (S x).I (((S x).formalIncidence a.1).1) → Fin d,
      let u : visit₀ := ⟨x,a.1,Data.formalFlip b.1,labels⟩
      visitSource u = a.2 ∧ visitTarget u = b.2 ∧ ∃ h : active₀ u,
        g = lineAction num₀ u.start.2 u.finish.2 (selected ⟨u,h⟩).2.2)

omit [(x : X) → Fintype (J x)] in
theorem lineLink_iff (x : X) (a b : point₀ x) (P Q : label₀ x) :
    heads.lineLink joint selected x (a,P) (b,Q) ↔
      ∃ g,heads.Transports joint selected x a b g ∧ g P = Q := by
  constructor
  · rintro (⟨w,u⟩|⟨ha,hb,labels,p,q,h,e⟩)
    · exact ⟨id,.inl ⟨w,rfl⟩,u⟩
    · exact ⟨_,.inr ⟨ha,hb,labels,p,q,h,rfl⟩,e.symm⟩
  · rintro ⟨g,⟨w,rfl⟩|⟨ha,hb,labels,p,q,h,rfl⟩,e⟩
    · exact .inl ⟨w,e⟩
    · exact .inr ⟨ha,hb,labels,p,q,h,e.symm⟩

omit [(x : X) → Fintype (J x)] in
theorem transport_of_pointStep (x : X) (a b : point₀ x) (edge : step₀ x a b) :
    ∃ g,heads.Transports joint selected x a b g := by
  rcases edge with w|⟨ha,hb,labels,_,p,q,live,bond⟩
  · exact ⟨id,.inl ⟨w,rfl⟩⟩
  · obtain ⟨hs,active,native⟩ := bond
    exact ⟨_,.inr ⟨ha,hb,labels,p,q,⟨⟨active,live⟩,hs,active,native⟩,rfl⟩⟩

omit [(x : X) → Fintype (J x)] in
theorem covers_of_transport (valid : heads.LocalLineTransport joint selected)
    (x : X) (a b : point₀ x) (h : reach₀ x a) (g : label₀ x → label₀ x)
    (step : heads.Transports joint selected x a b g) : heads.CoversLines x a b g := by
  rcases step with ⟨⟨_,_,u,v⟩,rfl⟩|⟨ha,hb,labels,p,q,ok,rfl⟩
  · have eq : b = (Data.formalFlip a.1,a.2) := Prod.ext u v
    subst b
    exact ⟨fun i => ⟨i,fun _ e => e⟩,fun j => ⟨j,fun _ e => e⟩⟩
  · exact valid x a b h ha hb labels p q ok

end Holant.Oracle.Modular.TerminalProjectors
