import Holant.MachineFibreLineList
import Holant.MachineFibreLineWire
import Holant.MachineFibreLineNames
import Holant.MachineFibrePointMarked
import Holant.ScalarCoverPointHolds

/-! At each physical head the line indices enumerate exactly the numerical readings of its embedded packet. -/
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

variable (c : ((terminalData T G ρ e i₀ z) x).C)
local notation "h₁" => (⟨x,c⟩ : Head)
local notation "place₁" => (headAt (pin₁) c)
local notation "grid₂" => (terminalHead model (h₁)).U
local notation "linePoint" => (fun (j : Cut.Used (heads.P (h₁))) (i : (grid₂).L.I) =>
  (⟨place₁,heads.tag (h₁) j,i⟩ : (w₁).Point))
local notation "slot₂" => (slotNumber (model:=model) (h₁))

omit [∀ x,Fintype (J x)] in
theorem lineList_head (j : Cut.Used (heads.P (h₁))) (i : (grid₂).L.I)
    (active : (w₁).hit (phase₁) (linePoint j i)) :
    pLine₁ (linePoint j i) := by
  let u := linePoint j i
  have marked := hit_witnessed (n₁).restart.valid ((n₁).scan.flat (n₁).phase) u active
  have count := heads.pointCount_at (h₁) j i marked active
  let X := (w₁).pointLift u
  let P := fun r => X * ((n₁).placement.packet u marked).T.lineProjector r * Xᴴ
  have read (r : Fin (heads.pointCount x c (slot₂ i) j.val)) (M : label₀ x) :
      (∃ nz : heads.P (h₁) j.val ≠ 0,heads.pointHolds (h₁) (slot₂ i) ⟨j.val,nz⟩ r M) ↔
        LineFrame (ν₁) (φ₁) ((frame₁) (place₁)).routeSpin (P (Fin.cast count r)) (lineSide false M) := by
    rw [lineFrame_iff]
    have q : heads.pointLine (h₁) (slot₂ i) j r = P (Fin.cast count r) :=
      heads.pointLine_at (h₁) j i marked active r
    rw [← q]
    exact ⟨fun ⟨_,r⟩ => r,fun h => ⟨j.property,h⟩⟩
  dsimp only [LineList,lineAt,lineCount]
  rw [heads.encodePoint_head,heads.blockNumber_tag]
  dsimp only [Data.formalWire,Data.formalSlot]
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  constructor
  · intro r
    exact ⟨_,(physicalLines_iff (charts₁) marked _).mpr ⟨Fin.cast count r,rfl⟩,read r⟩
  · intro Q hQ
    obtain ⟨r,rfl⟩ := (physicalLines_iff (charts₁) marked Q).mp hQ
    exact ⟨Fin.cast count.symm r,read _⟩

omit [∀ x,Fintype (J x)] in
theorem lineList_source (u : (w₁).Point) (side : ((pin₁) u.1).2 = false)
    (active : (w₁).hit (phase₁) u) : pLine₁ u := by
  let c := ((pin₁) u.1).1
  have eq : u.1 = headAt (pin₁) c := by
    apply (pin₁).injective
    rw [headAt,Equiv.apply_symm_apply]
    exact Prod.ext rfl side
  rcases u with ⟨p,b,i⟩
  generalize c = a at eq
  change p = headAt (pin₁) a at eq
  subst p
  obtain ⟨j,rfl⟩ := (heads.tag ⟨x,a⟩).surjective b
  exact heads.lineList_head x a j i active

end Holant.Oracle.Modular.TerminalProjectors
