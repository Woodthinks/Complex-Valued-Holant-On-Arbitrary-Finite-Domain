import Holant.MachineFibreLineHead
import Holant.MachineFibreLineAgree
import Holant.ResidueTerminalPointWire
import Holant.ResidueEmpiricalPlayback

/-! Both incidences of a physical edge share the same packet names. Reversing one incidence exchanges the two matrix indices. -/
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

open Oracle.Transfer Channel.Filtration.Controlled Pauli.Route
variable (x : X)
local notation "n₁" => (model x).model
local notation "w₁" => (n₁).scan.Selection
local notation "ν₁" => (n₁).place
local notation "φ₁" => (θ x).toRingHom
local notation "pin₁" => Many.ends (G x)
local notation "phase₁" => (n₁).scan.r.updated (n₁).scan.adjusted (n₁).phase
local notation "grid₁" => (model x).playback
local notation "charts₁" => Pauli.Sites.Selection.packets (n₁).placement.charts
local notation "phys₁" => (PhysicalLines charts₁)
local notation "enc₁" => (heads.encodePoint x)
local notation "frame₁" => ((grid₁).frame (model x).gauge)
local notation "pLine₁" => (fun u : (w₁).Point =>
  LineList (ν₁) (φ₁) ((frame₁) u.1).routeSpin ((enc₁) u).1.2 ((phys₁) u)
    (heads.lineAt x ((enc₁) u)))

omit [∀ x,Fintype (J x)] in
theorem lineList_across {u v : (w₁).Point} {Z : Matrix (SpaceAt u) (SpaceAt v) ℂ}
    (wire : (w₁).Wire u v Z) (h : pLine₁ u) : pLine₁ v := by
  have paired : (frame₁) v.1 = ((frame₁) u.1).dual := by
    have side := wire.ends (n₁).restart.aligned
    exact congrArg₂ ChartFrame.mk ((grid₁).src_paired u.1 v.1 side)
      ((grid₁).basis_paired (model x).gauge u.1 v.1 side)
  have next := LineList.dual (Q:=(phys₁) v) h
    (wire.physicalLines_flip (n₁).placement.coherent.packet (fun _ => rfl))
  dsimp only
  rw [paired,heads.encodePoint_wire x wire]
  exact next

omit [∀ x,Fintype (J x)] in
theorem lineList_physical (u : (w₁).Point) (active : (w₁).hit (phase₁) u) :
    pLine₁ u := by
  cases side : ((pin₁) u.1).2 with
  | false => exact heads.lineList_source x u side active
  | true =>
    obtain ⟨Z,wire⟩ := (w₁).to_peer u
    have flip : ((pin₁) ((w₁).peer u).1).2 = false := by
      rw [wire.ends (n₁).restart.aligned,side]
      rfl
    exact heads.lineList_across x wire.reverse
      (heads.lineList_source x ((w₁).peer u) flip ((wire.hit _).mp active))

end Holant.Oracle.Modular.TerminalProjectors
