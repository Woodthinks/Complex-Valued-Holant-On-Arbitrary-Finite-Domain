import Holant.ScalarCoverVertexWire

/-! Reading an integral head matrix in the common ordinal coordinates
of the retained register. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1250000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical MatrixOrder ComplexOrder
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

open UniformNormalMenus
variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=bookPalette D b M N) (E:=bookExclusions D b M N (coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D


open Data.TerminalLineAlphabet

variable (x : X) (c : (terminalData T G ρ e i₀ z x).C)
  (j : Cut.Used (heads.P ⟨x,c⟩)) (i : (terminalHead model ⟨x,c⟩).U.L.I)

local notation "n₀" => (model x).model
local notation "W" => (n₀).scan.Selection
local notation "grid₀" => (terminalHead model ⟨x,c⟩).U
local notation "tag₀" => heads.tag ⟨x,c⟩ j
local notation "num₀" => slotNumber (model:=model) ⟨x,c⟩ i
local notation "head₀" => headAt (Many.ends (G x)) c
local notation "point₀" => (⟨(head₀),(tag₀),i⟩ : (W).Point)
local notation "phase₀" => (n₀).scan.r.updated (n₀).scan.adjusted (n₀).phase
local notation "charts₀" => Pauli.Sites.Selection.packets (n₀).placement.charts



open Channel Pauli.Change
variable (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
  (u : heads.PointLines x)
local notation "name₀" => (fun t => heads.pointNameEquiv x pop (c,t) (u (c,t)))
local notation "slots₀" => heads.numberedSlots ⟨x,c⟩

open Oracle.Chart.Weyl
variable {p : ℕ} [CharP (Ω x) p] (large : Fintype.card D < p)


def letterTable {X K : Type} [Fintype X] [Zero K] (M : Matrix X X K) (a b : ℕ) : K :=
  if ha : a < Fintype.card X then
    if hb : b < Fintype.card X then M ((Fintype.equivFin X).symm ⟨a,ha⟩)
      ((Fintype.equivFin X).symm ⟨b,hb⟩)
    else 0
  else 0

omit [Fintype D] [DecidableEq D] [Nonempty D] in
theorem letterTable_read {X K : Type} [Fintype X] [Zero K]
    (M : Matrix X X K) (a b : X) :
    letterTable M (Fintype.equivFin X a).val (Fintype.equivFin X b).val = M a b := by
  simp only [letterTable,dite_eq_left (Fin.isLt _),Fin.eta,Equiv.symm_apply_apply]

def headTable (back : Bool) : ℕ → ℕ → Ω x :=
  let H := heads.wireLetter x c j i pop u large
  letterTable ((if back then H.V else H.U).map (n₀).place.reduce)

def headLookup (slot : Fin (Fintype.card D)) (back : Bool) : ℕ → ℕ → Ω x :=
  if h : ∃ t,(slots₀) t = slot then heads.headTable x c j h.choose pop u large back
    else fun _ _ => 0

theorem headLookup_apply (back : Bool) :
    heads.headLookup x c j pop u large ((slots₀) i) back = heads.headTable x c j i pop u large back := by
  unfold headLookup
  split
  next h =>
    exact congrArg (fun a => heads.headTable x c j a pop u large back)
      ((slots₀).injective h.choose_spec)
  next h => exact False.elim (h ⟨i,rfl⟩)

end Holant.Oracle.Modular.TerminalProjectors
