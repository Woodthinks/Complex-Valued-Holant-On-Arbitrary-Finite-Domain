import Holant.ClassicalRouteRegroupedPanel
import Holant.ClassicalRouteCatalogTransport

/-! Use the actual numerical panel prefix cells as the names of the
physical transfer registers in the shared route catalogue. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Pauli.Route

open Matrix Channel Cook.Directed ClassicalSum ClassicalSum.Family Oracle.Transfer Oracle.Tour
  Oracle.Routing Oracle.Chart.Transfer Display
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq Catalog.occupiedTuple sumFintype

variable {α D Ω O K L X : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle α} {S : Set (Gate G D)} [Fintype Ω] [DecidableEq Ω] [CommRing O] [Field K]
  [DecidableEq K] [Fintype K] [Field L]
  {w n b d : ℕ} {U : Oracle.Sorted (Oracle.Routing.Alphabet w)}
  (T : Site U n b d K) (V : Oracle.Sorted (Oracle.Routing.Alphabet w)) (guide : Guide n b) (limit : T.Limited guide w)
  (e : Fin d ≃ Ω × Ω) (φ : O →+* ℂ) (ρ : O →+* L) (j : K →+* L) (hφ : Function.Injective φ)
  (H : Physical S)

local notation "P" => Site.panelRegrouped T V guide (numberedRegroup e) limit
local notation "B" => fun q : Fin (P).batch.count => T.data (guide.routeAt q)

variable {A : ∀ q : Fin (Site.panelRegrouped T V guide (numberedRegroup e) limit).batch.count, Oracle.Transfer.Visits X b d ℂ (guide.routeAt q).steps}
  (spin : ∀ q : Fin (Site.panelRegrouped T V guide (numberedRegroup e) limit).batch.count, SpinPassage S Ω L (A q) (T.data (guide.routeAt q)))
  (matchRows : ∀ q : Fin (Site.panelRegrouped T V guide (numberedRegroup e) limit).batch.count, ((spin q).passage e φ ρ j hφ).Local)
  (menus : ∀ q : Fin (Site.panelRegrouped T V guide (numberedRegroup e) limit).batch.count, Menus (spin q).cert)

local notation "Pass" => fun q => SpinPassage.passage (spin q) e φ ρ j hφ

def regroupedPrefixCatalog (positive : 0 < d) : Catalog S (P).prefixLetters :=
  prefixCatalog (A := fun q : Fin (P).batch.count => (A q).schedule) (L := fun q : Fin (P).batch.count => (spin q).cert)
    (N := (P).prefixLetters) menus (fun c => ⟨c.1,c.2⟩) (fun c => ((matchRows c.1).labels H c.2).symm) H positive

variable (positive : 0 < d) (physical : Catalog S (Site.panelRegrouped T V guide (numberedRegroup e) limit).physicalLetters) (line : Catalog S (Site.panelRegrouped T V guide (numberedRegroup e) limit).lineLetters)

local notation "W" => (Oracle.Routing.Panel.sharedCatalog P physical line (Holant.Pauli.Route.regroupedPrefixCatalog T V guide limit e φ ρ j hφ H spin matchRows menus positive))

omit [Fintype K] in
theorem regrouped_prefix_reads (q : Fin (P).batch.count) (i : Fin ((guide.routeAt q).steps+2)) :
    Reads S ((W).place (sorts P)) ((W).sectors (sorts P)) (records ((spin q).cert.site 0) ((spin q).cert.site i))
      (record (Lists.payload (A q).schedule i)) (fun y => ((matchRows q).labels H i).symm ((P).aux y q i)) := by
  let slot : (P).Tag := .inr (.inr ⟨q,i⟩)
  exact (W).watch_as H (sorts P) slot slot rfl

theorem regrouped_catalog_trials
    (complexRead : Fin (P).batch.count → (P).row → X)
    (start : ∀ q : Fin (P).batch.count, Reads S ((W).place (sorts P)) ((W).sectors (sorts P))
      (menus q).start.P (menus q).start.E (fun y => (menus q).start.take (complexRead q y)))
    (visit : ∀ (q : Fin (P).batch.count) i, Reads S ((W).place (sorts P)) ((W).sectors (sorts P))
      ((menus q).visit i).P ((menus q).visit i).E (fun y => ((menus q).visit i).take (complexRead q y)))
    (ending : ∀ q : Fin (P).batch.count, (Pass q).Closed)
    (models : ∀ q : Fin (P).batch.count, (spin q).TerminalModel H (matchRows q))
    (Q : Fin (P).batch.count → Placement α D Ω)
    (fit : ∀ q : Fin (P).batch.count,Placement.Order (Physical.matrices (Q q)) ((spin q).cert.site 0) e.symm)
    (hx : ∀ (q : Fin (P).batch.count) y, (A q).schedule.available (complexRead q y))
    (hy : ∀ (q : Fin (P).batch.count) y, (B q).schedule.available ((P).physical y))
    (hk : ∀ (q : Fin (P).batch.count) y, Option.Rel (Pass q).initial ((A q).enter (complexRead q y)) ((B q).enter ((P).physical y)))
    (ht : ∀ (q : Fin (P).batch.count) y i, Option.Rel ((Pass q).localRel i) ((A q).action i (complexRead q y))
      ((B q).action i ((P).physical y))) :
    ∀ q : Fin (P).batch.count, Checks ((W).family H).withPins.family (φ.comp (residueDomain ρ j).subtype)
      (residueRestrict ρ j) (sorts P) ((P).batch.trial q) (P).physical (fun y => (P).aux y q) := by
  intro q
  apply Checks.withPins
  refine (spin q).certified (M := menus q) H (matchRows q) (ending q) (fit q) (models q) (P).physical (fun y => (P).aux y q) ?_
    (hx q) (hy q) (hk q) (ht q)
  exact ⟨start q,visit q,regrouped_prefix_reads T V guide limit e φ ρ j hφ H spin matchRows menus positive physical line q⟩

end Holant.Pauli.Route
