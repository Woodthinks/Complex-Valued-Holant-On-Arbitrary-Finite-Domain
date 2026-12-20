import Holant.MachineRegisteredSharedRatio
import Holant.ClassicalRouteRegroupedPanel
import Holant.ClassicalResidueExtension

/-! A single prefix catalog works for all bases of the inhabited
batch and uses the very same physical and line names as the sites. -/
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




local notation "ν" => (model x).model.place
local notation "pool" => (model x).model.restart.pool
local notation "fam" => (fun pre => (Panel).sharedFamily (heads.physicalCatalog x)
  (heads.permutedCatalog x pop line code) pre (model x).model.restart.valid)
local notation "labels" => Layout.sorts (Panel).U.sort (Panel).V.sort (Panel).W.sort

def TrialCatalog : Prop :=
  (Panel).batch.inhabited →
    ∃ pre : Display.Catalog pool (Panel).prefixLetters,
      ∀ (b₀ : (Panel).row) t, ((fam pre).integral (ν).A.subtype).Realizes (ν).reduce labels
        ((Panel).constraint b₀ t).rel

omit [(x : X) → Fintype (J x)] in
theorem trials_of_checks (pre : Display.Catalog pool (Panel).prefixLetters)
    (checks : ∀ j,Pauli.Route.Checks (fam pre) (ν).A.subtype (ν).reduce labels
      ((Panel).batch.trial j) (Panel).physical (fun y => (Panel).aux y j)) :
    heads.TrialCatalog x pop line code bound width site guide π limited := by
  intro _
  exact ⟨pre,fun b₀ => Pauli.Route.all (Panel) b₀ checks⟩

open ClassicalSum.Family in
omit [(x : X) → Fintype (J x)] in
theorem trials_of_restricted_checks (pre : Display.Catalog pool (Panel).prefixLetters)
    {L' : Type} [Field L'] (j : L' →+* Ω x)
    (checks : ∀ t,Pauli.Route.Checks (fam pre)
      ((ν).A.subtype.comp (residueDomain (ν).reduce j).subtype) (residueRestrict (ν).reduce j)
      labels ((Panel).batch.trial t) (Panel).physical (fun y => (Panel).aux y t)) :
    heads.TrialCatalog x pop line code bound width site guide π limited := by
  intro _
  refine ⟨pre,fun b₀ t => ?_⟩
  exact realizes_extend (ν).reduce j (fam pre) (ν).A.subtype (Pauli.Route.all (Panel) b₀ checks t)

end Holant.Oracle.Modular.TerminalProjectors
