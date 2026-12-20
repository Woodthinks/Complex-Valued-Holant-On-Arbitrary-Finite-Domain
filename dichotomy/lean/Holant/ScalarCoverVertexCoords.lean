import Holant.ResidueTerminalBookLayout
import Holant.MachineRegisteredSiteTest
import Holant.ScalarCoverVertexPort
import Holant.ScalarCoverVertexTensor
import Holant.MachineRegisteredPortProbe

/-! Head representatives give one integral tensor in the actual
book basis and one scalar for each occupied node. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart
  Pauli Pauli.Sites.Selection Pauli.Change
open scoped Classical

open UniformNormalMenus
variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]

  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=bookPalette D b M N) (E:=bookExclusions D b M N (coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)


open Quadratic Quadratic.Follows Many.Local
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
variable (book : ∀ x,UniformNormalMenus.NormalBook (model x).model)
  (x : X) (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
  {w : ℕ} (bound : Fintype.card D ≤ w)
  (q : heads.PointBlocks x) (u : heads.PointLines x) (v : Fin (G x).vertices)
local notation "n₀" => (model x).model
local notation "W" => (n₀).scan.Selection
local notation "phase₀" => (n₀).scan.r.updated (n₀).scan.adjusted (n₀).phase
local notation "charts₀" => Pauli.Sites.Selection.packets (n₀).placement.charts
local notation "pick₀" => (Data.TerminalAlphabet.chosen heads.P bound ⟨x,q⟩)
local notation "use₀" => (Data.TerminalAlphabet.chosen_live heads.P bound ⟨x,q⟩)
local notation "row₀" => (heads.choiceLocalRow x pick₀ use₀ v)
local notation "op₀" => packetOperator (Many.ends (G x)) (heads.pointProduct x pop u) v


open Pauli.Sites.Selection.Plan.Viewed

local notation "input₀" => (heads.bookInput book x)
local notation "ket₀" => ((W).ketAt input₀ v row₀)
local notation "chart₀" => (Book.packetChart (n₀).placement.slots v row₀)
local notation "test₀" => heads.pointSiteTest x pop bound input₀ q u v
local notation "expect₀" => heads.pointExpectation x pop input₀ q u v


variable {p : ℕ} [CharP (Ω x) p] (large : Fintype.card D < p)

def lineScale (c : Fin (G x).edges) : ℂˣ :=
  heads.wireScale x c ⟨pick₀ c,use₀ c⟩ pop u large

def lineGauge : ℂˣ := ∏ t : (W).Positions v,heads.portScale x v t.1 (row₀ t.1) pop u t.2 large

def siteLetter (t : (W).Positions v) :
    Matrix ((W).Row v row₀ t) ((W).Row v row₀ t) (n₀).place.A :=
  heads.portLetter x v t.1 (row₀ t.1) pop u t.2 large

theorem lineGauge_val :
    (heads.lineGauge x pop bound q u v large).val =
      incidenceGauge (G x) (heads.lineScale x pop bound q u large) v := by
  unfold lineGauge incidenceGauge
  rw [Fintype.prod_sigma,show ∀ f : ports (G x) v → ℂˣ,(∏ t,f t).val = ∏ t,(f t).val from
    fun f => map_prod (Units.coeHom ℂ) f _]
  refine Finset.prod_congr rfl fun i _ => ?_
  let e := (Many.ends (G x) ⟨v,i⟩).1
  have same : heads.localBlockEquiv x v i (row₀ i) = ⟨pick₀ e,use₀ e⟩ :=
    Subtype.ext (heads.choiceLocalRow_number x pick₀ use₀ v i)
  have step := heads.portScale_prod x v i (row₀ i) pop u large
  rw [same] at step
  refine (congrArg (fun a : ℂˣ => a.val) step).trans ?_
  dsimp only
  cases (Many.ends (G x) ⟨v,i⟩).2 <;> rfl

theorem siteLetter_blank (t : (W).Positions v) (off : t ∉ (W).retainedAt input₀ v row₀) :
    heads.siteLetter x pop bound q u v large t = 1 := by
  exact (heads.portLetter_blank x v t.1 (row₀ t.1) pop u t.2 large
    (fun on => off (((W).retained_iff input₀ v row₀ t).mpr (((book x).scaled.hit).mp on)))).1

theorem siteLetter_up (aligned : heads.siteAligned x bound q u v) (live : (ket₀) ≠ 0) :
    (Weyl.liftedTensor (heads.siteLetter x pop bound q u v large)).map (n₀).place.A.subtype =
      (heads.lineGauge x pop bound q u v large).val • ((chart₀)ᴴ * (op₀) * (chart₀)) := by
  let a : Occupied W input₀ v := ⟨row₀,live⟩
  let scale := fun t : (W).Positions v => heads.portScale x v t.1 (row₀ t.1) pop u t.2 large
  let p := heads.probeSlots x pop bound q u v
  let R := fun i => (rowFrame (n₀).placement.slots v row₀ i).val
  have amount : (heads.lineGauge x pop bound q u v large).val = ∏ i,(scale i).val :=
    map_prod (Units.coeHom ℂ) scale _
  rw [amount,Book.packetChart_move (F:=(n₀).placement.slots) a (op₀) (kron p)
    (heads.probeSlots_expansion x pop bound q u v aligned)]
  exact Weyl.liftedTensor_conjugate (ν:=(n₀).place) (heads.siteLetter x pop bound q u v large) R p scale
    (fun t => heads.portLetter_up x v t.1 (row₀ t.1) pop u t.2 large)

end Holant.Oracle.Modular.TerminalProjectors
