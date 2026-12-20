import Holant.MachineFibrePointLabel
import Holant.MachineFibreLineDistinct

/-! Each numbered line determines a unique specialization, and two different line indices have disjoint numerical images. -/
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

local notation "node₀" => (fun (x : X) (p : point₀ x) => (⟨x,(S x).formalWire p.1⟩ : Head))
local notation "slot₀" => (fun (x : X) (p : point₀ x) => (S x).formalSlot p.1)

abbrev lineCount (x : X) (p : point₀ x) :=
  heads.pointCount x ((S x).formalWire p.1) (slot₀ x p) p.2

def lineAt (x : X) (p : point₀ x) (i : Fin (heads.lineCount x p)) (M : label₀ x) : Prop :=
  ∃ nz : heads.P (node₀ x p) p.2 ≠ 0,heads.pointHolds (node₀ x p) (slot₀ x p) ⟨p.2,nz⟩ i M

omit [(x : X) → Fintype (J x)] in
theorem lineAt_unique (x : X) (p : point₀ x) (i : Fin (heads.lineCount x p)) (M N : label₀ x)
    (m : heads.lineAt x p i M) (n : heads.lineAt x p i N) : M = N := by
  obtain ⟨nz,g⟩ := m
  obtain ⟨_,h⟩ := n
  exact BasisMap.Holds.unique g h

omit [(x : X) → Fintype (J x)] in
theorem pointHolds_unique (q : Head) (r : Fin d) (j : Cut.Used (heads.P q))
    (i : Fin (heads.pointCount q.1 q.2 r j.val)) {M N : label₀ q.1}
    (g : heads.pointHolds q r j i M) (h : heads.pointHolds q r j i N) : M = N :=
  BasisMap.Holds.unique g h

omit [(x : X) → Fintype (J x)] in
theorem pointHolds_distinct (q : Head) (r : Fin d) (j : Cut.Used (heads.P q))
    (marked : heads.PointMarked q r j.val)
    (i k : Fin (heads.pointCount q.1 q.2 r j.val)) {M : label₀ q.1}
    (g : heads.pointHolds q r j i M) (h : heads.pointHolds q r j k M) : i = k := by
  by_contra ne
  let W := (model q.1).model.scan.Selection
  let C := Pauli.Sites.Selection.packets (model q.1).model.placement.charts
  let t := heads.pointHead q r j.val marked
  let n := heads.pointCount_marked q.1 q.2 r j.val marked
  let e := finCongr n
  have names (a : Fin (heads.pointCount q.1 q.2 r j.val)) :
      heads.pointLine q r j a = W.headPacketLine C t (e a) := by
    unfold pointLine
    exact dite_eq_left marked
  have actual : Conditional.Sectors (W.headPacketLine C t) :=
    Slot.Hilbert.packetLine_sectors _ _ (Slot.chart_iso ((W.item t.1).L.iso t.2.val.1) t.2.val.2)
  have left : (terminalFrame model q).HoldsMatrixSector (model q.1).model.place
      (θ q.1).toRingHom (heads.pointLine q r j i) M := g
  have right : (terminalFrame model q).HoldsMatrixSector (model q.1).model.place
      (θ q.1).toRingHom (heads.pointLine q r j k) M := h
  rw [names i] at left
  rw [names k] at right
  exact left.separate right (actual.idem _) (actual.orth _ _ (e.injective.ne ne))
    (Slot.Hilbert.packetLine_trace _ _ (Slot.chart_iso ((W.item t.1).L.iso t.2.val.1) t.2.val.2) _)

end Holant.Oracle.Modular.TerminalProjectors
