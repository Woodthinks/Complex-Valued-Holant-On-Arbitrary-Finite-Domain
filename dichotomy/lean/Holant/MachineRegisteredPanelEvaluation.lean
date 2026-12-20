import Holant.MachineRegisteredEvaluation
import Holant.MachineRegisteredSiteProbe
import Holant.MachineRegisteredSitePanel
import Holant.MachineRegisteredPhysicalLines
import Holant.MachineRegisteredWeightedRoute

/-! On the direct product of line alphabets the reset is the identity.
The local predicates and the global residue belong to the same
prefix, sector and line catalogue. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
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




variable (f : ∀ v,(ports (G x) v → D) → ℂ)
  (available : ∀ v,Pauli.Assembly.Available ((model x).model.restart.sites.P v)
    (model x).model.restart.pool (f v))
  {κ : Type} [Field κ] [DecidableEq κ] {a b' : ℕ}

local notation "ν" => (model x).model.place
local notation "pool" => (model x).model.restart.pool
local notation "fam" => (fun pre => (Panel).sharedFamily (heads.physicalCatalog x)
  (heads.permutedCatalog x pop line code) pre (model x).model.restart.valid)
local notation "labels" => Layout.sorts (Panel).U.sort (Panel).V.sort (Panel).W.sort
local notation "values" => heads.siteValue x pop bound width site guide π limited line κ f
local notation "reset₀" => (fun _ : (Panel).choice => RegisteredReset.direct (Panel).wire)

include available in
omit [(x : X) → Fintype (J x)] [DecidableEq κ] in
theorem siteValue_realized
    (pre : Display.Catalog pool (Panel).prefixLetters)
    (i : Fin (S x).nodes.entries.length) :
    ((fam pre).integral (ν).A.subtype).Realizes (ν).reduce labels
      {y : (Panel).row | values i y ≠ 0} := by
  have h := heads.site_test_on_panel x pop line code bound width site guide π limited pre f
    available ((S x).nodes.order.symm i)
  simp only [heads.siteValue_ne]
  exact h

omit [(x : X) → Fintype (J x)] in
theorem direct_line_support (B : (Panel).choice → Option (Block (Panel).wire κ a b'))
    (j : κ →+* Ω x)
    (ev : ∀ q u,heads.EvaluatesLine x pop line bound f q u (j (Block.lines (B q) u)))
    (y : (Panel).row) :
    (Panel).repeatedLines B reset₀ ((Panel).physical y) ((Panel).lineRow y) ≠ 0 ↔
      ∀ i,values i y ≠ 0 := by
  rw [heads.all_siteValues x pop bound width site guide π limited line κ f y]
  have read := (ev ((Panel).physical y) ((Panel).lineRow y)).1
  rw [map_ne_zero j] at read
  exact read

include available in
omit [(x : X) → Fintype (J x)] in
theorem direct_line_residue (pre : Display.Catalog pool (Panel).prefixLetters)
    (B : (Panel).choice → Option (Block (Panel).wire κ a b')) (j : κ →+* Ω x)
    (ev : ∀ q u,heads.EvaluatesLine x pop line bound f q u (j (Block.lines (B q) u))) :
    (fam pre).residue (ν).A.subtype (ν).reduce labels
      (fun y : (Panel).row => j ((Panel).repeatedLines B reset₀ ((Panel).physical y) ((Panel).lineRow y))) :=
  heads.point_ratio_on_panel x pop line code bound width site guide π limited pre f available
    (fun q u => j (Block.lines (B q) u))
    (fun q u => heads.evaluatesLine_zero x pop line bound f q u (ev q u))
    (fun q u => (ev q u).2)

end Holant.Oracle.Modular.TerminalProjectors
