import Holant.ScalarCoverBookedSpins
import Holant.ScalarCoverBookedCoefficients
import Holant.ScalarCoverPointSearch
import Holant.ScalarCoverSiteFrame
import Holant.ScalarCoverPointRead

/-! The input to the numerical line reader is the actual registered
wire, slot and live sector. The order in the register book recovers
these same indices at both physical incidences. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  UniformNormalMenus Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

private theorem read_at_matching_place {A Z : Type} {J : A → Type}
    (read : ∀ a,Z → J a → Prop) (pick : ∀ a,J a)
    (p : A × Z) (a : A) (z : Z) (j : J a)
    (place : p = (a,z)) (label : j = pick a)
    (found : read p.1 p.2 (pick p.1)) : read a z j := by
  subst p j
  exact found

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N : FiniteForm.Menu} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=bookPalette D b M N) (E:=bookExclusions D b M N E) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (book : ∀ x,NormalBook (model x).model)
  (choice : ∀ x,((terminalData T G ρ e i₀ z) x).C → Fin (Fintype.card D))
  (live : ∀ x c,heads.P ⟨x,c⟩ (choice x c) ≠ 0)
  (x : X)

local notation "W" => (model x).model.scan.Selection
local notation "B" => (model x).model.placement.viewed

variable (large : ∀ x,Fintype.card D < p x)
  (occupied : ∀ x v,(model x).model.scan.Selection.ketAt (heads.bookInput book x) v
    (heads.choiceLocalRow x (choice x) (live x) v) ≠ 0)
  (s : heads.BookedSector book choice live x)

local notation "input" => (heads.bookInput book)
local notation "flat" => (heads.bookInput_flat book)
local notation "lo" => (heads.choiceJointLayout joint choice live large (input) (flat) occupied x).layout

variable (v : Fin (((terminalData T G ρ e i₀ z) x).nodes.entries.length))

local notation "site₀" => ((S x).nodes.order.symm v)

local notation "rr" => (heads.bookedRegisterPortOrder joint book choice live x large occupied s v)

open Pauli.Change Oracle.Chart.Weyl

local instance bookedPointsAlgebra (u : X) : Algebra (S u).K (J u) :=
  inferInstanceAs (Algebra (K u) (J u))

variable {w : ℕ}
  (packets : Data.PhysicalLayout.HeadPacketReads enc l (fun u => ((heads.choiceJointLayout joint choice live large (heads.bookInput book) (heads.bookInput_flat book) occupied) u).layout) w)

open Channel.Filtration.Physical Oracle.Chart.JointFrame Pauli.Slot.Array
local notation "labels₀" => (s.occupation () (site₀)).val

local notation "port₀" => (fun i : Fin ((lo).regArity v) => ((rr).index i).val)
local notation "wire₀" => (fun i : Fin ((lo).regArity v) => ((lo).regAddress v i).1)
local notation "name₀" => (fun i => localHead (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) (G:=G) x (site₀) i)
local notation "atNumber" => (fun t : (W).Positions (site₀) =>
  slotNumber (model:=model) ((name₀) t.1) (((B).rename ⟨(site₀),t.1⟩).axis t.2))
local notation "atBlock" => (fun i => heads.localBlockEquiv x (site₀) i ((labels₀) i))
local notation "packet₀" => (fun i => packets.line x ((wire₀) i))

def bookedPointReads : Prop :=
  ∀ i,
    let k := (lo).registeredPlace i
    heads.pointRead joint ⟨x,k.1⟩ k.2 ⟨choice x k.1,live x k.1⟩ (packets.line x i)

theorem bookedPoint_place (i : Fin ((lo).regArity v)) :
    (lo).registeredPlace ((wire₀) i) = (((name₀) ((port₀) i).1).2,(atNumber) ((port₀) i)) := by
  let t := (port₀) i
  have place : (lo).registeredPlace ((wire₀) i) =
      Data.PhysicalLayout.formalPlace (S x) ((lo).regTip v i).val.1 := by
    exact congrArg (fun k : {k // (lo).retained k} => Data.PhysicalLayout.formalPlace (S x) k.val)
      ((lo).regBook.order.symm_apply_apply ⟨((lo).regTip v i).val.1,((lo).regTip v i).property.1⟩)
  refine place.trans ((congrArg (fun e : Data.FormalEnd (S x) d =>
    Data.PhysicalLayout.formalPlace (S x) e.1) ((rr).ends i).symm).trans ?_)
  exact Prod.ext (routeFormalEnd_wire (model:=model) x ⟨⟨(site₀),t.1⟩,t.2⟩)
    (routeFormalEnd_slot (model:=model) x ⟨⟨(site₀),t.1⟩,t.2⟩)

theorem bookedPoint_read
    (reads : heads.bookedPointReads joint book choice live x large occupied packets)
    (i : Fin ((lo).regArity v)) :
    let t := (port₀) i
    heads.pointRead joint ((name₀) t.1) ((atNumber) t) ((atBlock) t.1) ((packet₀) i) := by
  let t := (port₀) i
  exact read_at_matching_place (A:=(S x).C) (Z:=Fin d)
    (J:=fun c => Cut.Used (heads.P ⟨x,c⟩))
    (fun c z j => heads.pointRead joint ⟨x,c⟩ z j ((packet₀) i))
    (fun c => ⟨choice x c,live x c⟩) ((lo).registeredPlace ((wire₀) i))
    ((name₀) t.1).2 ((atNumber) t) ((atBlock) t.1)
    (heads.bookedPoint_place joint book choice live x large occupied s v i)
    (heads.site_label choice live x (site₀) (labels₀)
      (heads.bookedSector_row book choice live x s (site₀)) t.1)
    (reads ((wire₀) i))

end Holant.Oracle.Modular.TerminalProjectors
