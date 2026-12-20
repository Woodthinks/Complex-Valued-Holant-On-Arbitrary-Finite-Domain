import Holant.MachineRegisteredTrialLabels
import Holant.MachineRegisteredTrials
import Holant.MachineRegisteredPortProduct
import Holant.ResidueTerminalChoiceMate
import Holant.ClassicalRegisteredPortRead
import Holant.ClassicalRegisteredVisits

/-! The physical choice in a shared table selects one incidence row.
A single head coordinate therefore suffices for both ends of every edge. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 460000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical MatrixOrder ComplexOrder
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := L) (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D



open Oracle.Routing ClassicalSum Data.TerminalLineAlphabet Many.Local
attribute [local instance] Pauli.Route.sumFintype

variable (x : X) (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
  (line : heads.PointOrder x) (code : heads.DirectCodes x)

variable {w n r : ℕ} {Q : Type} [Field Q] [DecidableEq Q] (bound : Fintype.card D ≤ w)
  (width : max 1 (Fintype.card D * (Fintype.card D)^2) ≤ w)
  (site : Oracle.Transfer.Site (Data.TerminalAlphabet.sort heads.P bound x) n (Fintype.card D) r Q)
  (guide : Oracle.Tour.Guide n (Fintype.card D))
  (π : Equiv.Perm (Fin r × Fin r)) (limited : site.Limited guide w)

local notation "Lines" => Data.TerminalLineAlphabet.sort (l := d^2) heads.P heads.pointCount width x
local notation "Panel" => Oracle.Transfer.Site.panelRegrouped site Lines guide π limited




local notation "ν" => (model x).model.place
local notation "pool" => (model x).model.restart.pool
local notation "fam" => (fun pre => (Panel).sharedFamily (heads.physicalCatalog x)
  (heads.permutedCatalog x pop line code) pre (model x).model.restart.valid)
local notation "labels" => Layout.sorts (Panel).U.sort (Panel).V.sort (Panel).W.sort


local notation "n₀" => (model x).model
local notation "W₀" => (n₀).scan.Selection
local notation "cat₀" => (fun pre => (Panel).sharedCatalog (heads.physicalCatalog x)
  (heads.permutedCatalog x pop line code) pre)

omit [(x : X) → Fintype (J x)] in
theorem trial_label_reads (pre : Display.Catalog pool (Panel).prefixLetters)
    (p : Σ v,ports (G x) v) :
    Display.Reads pool ((cat₀ pre).place labels) ((cat₀ pre).sectors labels)
      ((n₀).restart.sites.position p) ((W₀).item p).E
      (fun y => heads.trialLabels x bound ((Panel).physical y) p) := by
  let pin := Many.ends (G x)
  let c := (pin p).1
  let tag : (Panel).Tag := .inl c
  refine (W₀).port_sector_read (pin := pin) (n₀).restart.aligned (fun _ => rfl) p
    (fun y => heads.selectedTag ⟨x,c⟩ ((Panel).physical y c)) _ ?_ ?_
  · exact (cat₀ pre).watch_as (n₀).restart.valid labels tag tag rfl
  · intro y
    let q : heads.PointBlocks x := (Panel).physical y
    let pick := Data.TerminalAlphabet.chosen heads.P bound ⟨x,q⟩
    let use := Data.TerminalAlphabet.chosen_live heads.P bound ⟨x,q⟩
    exact heads.port_sector_face x p.1 p.2 (heads.trialLabels x bound q p) _
      (heads.choiceLocalRow_number x pick use p.1 p.2).symm

end Holant.Oracle.Modular.TerminalProjectors
