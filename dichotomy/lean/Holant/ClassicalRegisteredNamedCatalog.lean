import Holant.ClassicalRegisteredVisits
import Holant.ResidueBookedTrials
import Holant.ClassicalRouteRegroupedCatalog

/-! A whole batch of closed named physical histories supplies one
prefix catalogue. Only the initial and visit letters are read. -/
set_option autoImplicit false
set_option quotPrecheck false
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed ClassicalSum ClassicalSum.Family Oracle.Transfer Oracle.Tour
  Oracle.Routing Oracle.Chart.Transfer Display Route
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq Catalog.occupiedTuple sumFintype

variable {α D V K L : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle α} {S : Set (Gate G D)} [Fintype V] [Field K] [DecidableEq K] [Fintype K] [Field L]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection} {he : ∀ p,N.e p = Equiv.refl D}
  {f : ∀ v,Change.Config (Local I (fun _ => D) v) → ℂ}
  {w n : ℕ} {U : Oracle.Sorted (Oracle.Routing.Alphabet w)}
  (T : Site U n (Fintype.card D) (Fintype.card (D × D)) K)
  (V₀ : Oracle.Sorted (Oracle.Routing.Alphabet w)) (guide : Guide n (Fintype.card D))
  (limit : T.Limited guide w)
  (ν : Descent.Place L) (ι : K →+* L) (name : BlockNames W (Fintype.card D))
  (H : Physical S) (hf : W.Flat f)

local notation "e₀" => matrixAlphabet D
local notation "P₀" => Site.panelRegrouped T V₀ guide (numberedRegroup e₀) limit
local notation "Q₀" => Fin guide.tickets.length
variable (path : ∀ q : Fin guide.tickets.length, NumberedHistory W he (guide.routeAt q).steps)
  (rows : ∀ q : Fin guide.tickets.length,(path q).ArithmeticRows (T.data (guide.routeAt q)))
  (frame : W.Formal → SpinFrame D L)

local notation "enter₀" => fun q : Q₀ => (path q).startLabel name H
local notation "visit₀" => fun q : Q₀ => (path q).stepLabel name H hf
local notation "A₀" => fun q : Q₀ => (path q).visitsOnLabels name H hf
local notation "B₀" => fun q : Q₀ => T.data (guide.routeAt q)
local notation "spin₀" => fun q : Q₀ => (path q).namedSpinPassage name H hf
  (enter₀ q) (visit₀ q) (rows q) frame
local notation "pass₀" => fun q : Q₀ => (spin₀ q).passage e₀ ν.A.subtype ν.reduce ι Subtype.val_injective
local notation "menu₀" => fun q : Q₀ => (path q).namedMenus name H hf (enter₀ q) (visit₀ q)


set_option maxHeartbeats 420000 in
theorem named_trials (physical : Catalog S (P₀).physicalLetters) (lineCatalog : Catalog S (P₀).lineLetters)
    (choose : (P₀).choice → W.IncidenceLabels)
    (read : ∀ (pre : Catalog S (P₀).prefixLetters) (p : Σ v,I v),
      Display.Reads S ((Oracle.Routing.Panel.sharedCatalog P₀ physical lineCatalog pre).place (sorts P₀)) ((Oracle.Routing.Panel.sharedCatalog P₀ physical lineCatalog pre).sectors (sorts P₀))
        (N.position p) (W.item p).E (fun y => choose ((P₀).physical y) p))
    (matchRows : ∀ q : Q₀,(pass₀ q).Local)
    (returns : ∀ q : Q₀,(path q).site (Fin.last _) = (path q).site 0)
    (models : ∀ q : Q₀,(spin₀ q).TerminalModel H (matchRows q))
    (supported : ∀ x,T.supported x)
    (start : ∀ (q : Q₀) x, Option.Rel (pass₀ q).initial ((A₀ q).enter (choose x)) ((B₀ q).enter x))
    (visit : ∀ (q : Q₀) x i, Option.Rel ((pass₀ q).localRel i) ((A₀ q).action i (choose x))
      ((B₀ q).action i x)) :
    ∃ pre : Catalog S (P₀).prefixLetters,∀ b t,
      (((P₀).sharedFamily physical lineCatalog pre H).integral ν.A.subtype).Realizes ν.reduce (sorts P₀)
        ((P₀).constraint b t).rel := by
  let positive : 0 < Fintype.card (D × D) := Fintype.card_pos
  let pre := regroupedPrefixCatalog (A := A₀) T V₀ guide limit e₀ ν.A.subtype ν.reduce ι Subtype.val_injective
    H spin₀ matchRows menu₀ positive
  let W₀ : Catalog S (P₀).D := Oracle.Routing.Panel.sharedCatalog P₀ physical lineCatalog pre
  let complexRead : (P₀).row → W.IncidenceLabels := fun y => choose ((P₀).physical y)
  have enters (q : Q₀) := (path q).startLabel_read name H W₀ (sorts P₀) complexRead (read pre)
  have visits (q : Q₀) i := (path q).stepLabel_read name H hf W₀ (sorts P₀) complexRead (read pre) i
  have full := regrouped_catalog_trials (A := A₀) T V₀ guide limit e₀ ν.A.subtype ν.reduce ι
    Subtype.val_injective H spin₀ matchRows menu₀ positive physical lineCatalog
    (fun _ => complexRead) enters visits
    (fun q => (path q).namedSpinPassage_closed name H hf (enter₀ q) (visit₀ q) ν ι
      (rows q) frame (returns q))
    models (fun q => N.position ((path q).site 0).1)
    (fun q => (path q).named_fit_start name H hf (enter₀ q) (visit₀ q))
    (fun q y => (path q).visitsOnLabels_available name H hf (choose ((P₀).physical y)))
    (fun q y => T.available (guide.routeAt q) (supported ((P₀).physical y)))
    (fun q y => start q ((P₀).physical y)) (fun q y => visit q ((P₀).physical y))
  exact ⟨pre,fun b => trials_in_residue_field P₀ ((P₀).sharedFamily physical lineCatalog pre H)
    b ν.A.subtype ν.reduce ι full⟩

end Holant.Pauli.Sites.Selection
