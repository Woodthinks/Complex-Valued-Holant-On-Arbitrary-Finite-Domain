import Holant.ClassicalRouteRegisters
import Holant.ClassicalCatalogRelabel
import Holant.ClassicalRouteObservations

/-! Every auxiliary route coordinate uses its own physical prefix
register. The recovered ordinal names may differ from the names in the
complex schedule. Renaming preserves the equality gate on the prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Pauli.Route

open Matrix Channel Cook.Directed ClassicalSum Oracle.Transfer Display
open scoped Classical

@[instance_reducible] def sumFintype {σ τ : Type} {P : σ → Type} {N : τ → Type}
    [∀ u,Fintype (P u)] [∀ t,Fintype (N t)] (z : σ ⊕ τ) : Fintype (Sum.elim P N z) := by
  cases z with
  | inl z => exact ‹∀ u,Fintype (P u)› z
  | inr z => exact ‹∀ t,Fintype (N t)› z

attribute [local instance] sumFintype

variable {C D J τ : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Bundle C} {S : Set (Gate G D)}
  {X : J → Type} {b d : ℕ} {A : ∀ j, Schedule (X j) b d ℂ}
  {L : ∀ j, Lists S (A j)} (M : ∀ j, Menus (L j))
  {N : τ → Type} [∀ t,Fintype (N t)]
  (slot : τ → Σ j, Fin ((A j).steps + 1))
  (name : ∀ t, N t ≃ (A (slot t).1).Label (slot t).2)

def prefixCatalog (H : Physical S) (hd : 0 < d) : Catalog S N where
  A _ := (Fin d × Fin d) × (Fin d × Fin d)
  occupied _ := by
    let _ : NeZero d := ⟨Nat.ne_of_gt hd⟩
    infer_instance
  P t := records ((L (slot t).1).site 0) ((L (slot t).1).site (slot t).2)
  E t := record (Lists.payload (A (slot t).1) (slot t).2) ∘ name t
  code t := ((M (slot t).1).prefixNamed H (slot t).2).code.rename (name t)

namespace PrefixCatalog

attribute [local instance] tupleSort Family.tupleEq

variable {I σ : Type} [Fintype I] [DecidableEq I]
  {P : σ → Type} [∀ u,Fintype (P u)]
  (W : Catalog S P) (H : Physical S) (hd : 0 < d) (s : I → σ ⊕ τ)

theorem reads (i : I) (t : τ) (h : s i = .inr t) :
    let R := W.combined (prefixCatalog M slot name H hd)
    Reads S (R.place s) (R.sectors s)
      (records ((L (slot t).1).site 0) ((L (slot t).1).site (slot t).2))
      (record (Lists.payload (A (slot t).1) (slot t).2))
      (fun x => name t (cast (congrArg (Sum.elim P N) h) (x i))) :=
  (W.combined (prefixCatalog M slot name H hd)).watch_as H s i (.inr t) h

end PrefixCatalog
end Holant.Pauli.Route
