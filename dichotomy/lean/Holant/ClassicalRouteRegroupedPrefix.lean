import Holant.ClassicalRoutePoweredNumbered
import Holant.ClassicalRouteCheck

/-! The regrouped terminal moment is realized on the named last
prefix of the actual route passage. The physical coordinates and
the prefix labels are those of the same observer. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Pauli.Route.Passage

open Matrix Channel Cook.Directed ClassicalSum ClassicalSum.Cycle Oracle.Transfer
  Oracle.Chart.Transfer Display Lists
open scoped MatrixOrder ComplexOrder Kronecker Classical

attribute [local instance] tupleSort Family.tupleEq Catalog.occupiedTuple

variable {α D X Y Ω σ I O K : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D]
  [Nonempty D] [Fintype Ω] [DecidableEq Ω] {G : Bundle α} {S : Set (Gate G D)}
  {D' : σ → Type} [∀ u,Fintype (D' u)] [Fintype I] [DecidableEq I] {s : I → σ}
  [CommRing O] [Field K] [DecidableEq K] [Fintype K]
  {b d n : ℕ} {A : Oracle.Transfer.Visits X b d ℂ n} {B : Oracle.Transfer.Visits Y b d K n}
  {φ : O →+* ℂ} {ρ : O →+* K} {L : Passage S φ ρ A B}
  {W : Catalog S D'} {M : Menus L.cert} {x : Tuple D' s → X}
  {t : ∀ i, Tuple D' s → A.schedule.Label i}

theorem terminal_regrouped_valid (m : L.Local) (H : Physical S) (h : Observes W s M x t)
    (endPlace : L.cert.site (Fin.last _) = L.cert.site 0) {Q : Placement α D Ω}
    (e : Fin d ≃ Ω × Ω) (fit : Placement.Order (Physical.matrices Q) (L.cert.site 0) e.symm)
    {m' : ℕ} (hm : 0 < m') (wins : Oracle.Transfer.Key b d K → Bool)
    {v : A.schedule.Label (Fin.last _) → K}
    (moments : ∀ i, ∃ z : O, φ z = gate m' (regroupMap ((payload A.schedule (Fin.last _) i).submatrix
      (e.symm.prodCongr e.symm) (e.symm.prodCongr e.symm))) ∧ ρ z = v i)
    (test : ∀ i, v i ≠ 0 ↔ wins (lastLabel m H i) = true) :
    ((W.family H).integral φ).Realizes ρ s {z | wins (lastLabel m H (t (Fin.last _) z)) = true} := by
  have g := M.prefixNamed H (Fin.last _)
  have act := (show ∀ V, V = L.cert.site 0 → Available S
    (records (L.cert.site 0) (L.cert.site (Fin.last _)))
    (record (payload A.schedule (Fin.last _))) V.dual (L.cert.site 0)
    (payload A.schedule (Fin.last _)) → Available S
    (records (L.cert.site 0) (L.cert.site (Fin.last _)))
    (record (payload A.schedule (Fin.last _))) (L.cert.site 0).dual (L.cert.site 0)
    (payload A.schedule (Fin.last _)) from fun _ hv h => hv ▸ h) _ endPlace g.acts
  exact terminal_from_numbered_moments W H g.code (h.read (Fin.last _)) e fit act hm moments test

end Holant.Pauli.Route.Passage
