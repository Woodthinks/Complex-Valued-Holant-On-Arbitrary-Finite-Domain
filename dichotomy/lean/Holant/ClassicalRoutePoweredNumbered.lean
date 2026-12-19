import Holant.ClassicalRoutePoweredRead
import Holant.MachineRouteNativeTrace
import Holant.ClassicalRouteNumbered

/-! The numbering of matrix indices does not change the regrouped
terminal test. The physical certificate uses the underlying spin
indices before the ordinary matrix alphabet numbering. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli.Route

open Matrix Cook.Directed ClassicalSum ClassicalSum.Cycle Conditional Display Oracle.Chart.Transfer
open scoped Classical

variable {C D X Y A I : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)} [Fintype I]
  {U : Placement C D A} {Q : Placement C D X} {V : Placement C D Y} {E : I → Channel.Op A}
  {M : I → Map Y Y}

theorem regroup_available_numbered (e : Y ≃ X × X) (fit : Placement.Order (Physical.matrices Q) V e.symm)
    (h : Available S U E V.dual V M) :
    Available S U E (Q.pair Q).dual (Q.pair Q)
      (fun i => regroupMap ((M i).submatrix (e.symm.prodCongr e.symm) (e.symm.prodCongr e.symm))) := by
  apply regroup_available
  have z := ((same U).parallel ((dual_order fit).parallel fit)).move h
  rw [control_move] at z
  exact z

attribute [local instance] tupleSort Family.tupleEq Catalog.occupiedTuple

variable {σ J O K : Type} {L : σ → Type} [∀ s,Fintype (L s)] [Fintype J] [DecidableEq J]
  [CommRing O] [Field K] [Fintype K] [DecidableEq D] [Nonempty D]
  [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
  {φ : O →+* ℂ} {ρ : O →+* K} {s : J → σ} {x : Tuple L s → I}

theorem terminal_from_numbered_moments (W : Catalog S L) (H : Physical S) (code : Code S U E)
    (read : Reads S (W.place s) (W.sectors s) U E x)
    (e : Y ≃ X × X) (fit : Placement.Order (Physical.matrices Q) V e.symm)
    (avail : Available S U E V.dual V M)
    {m : ℕ} (hm : 0 < m) {wins : I → Prop} {values : I → K}
    (moments : ∀ i, ∃ z : O,
      φ z = gate m (regroupMap ((M i).submatrix (e.symm.prodCongr e.symm) (e.symm.prodCongr e.symm))) ∧
        ρ z = values i)
    (test : ∀ i, values i ≠ 0 ↔ wins i) :
    ((W.family H).integral φ).Realizes ρ s {y | wins (x y)} :=
  terminal_from_available_moment W H code read (gate_realized H code (regroup_available_numbered e fit avail) hm)
    moments test

end Holant.Pauli.Route

namespace Holant.Oracle.Chart.Transfer

open Matrix ClassicalSum.Cycle

variable {X Y K : Type} [Field K]

def numberedRegroup (e : Y ≃ X × X) : Equiv.Perm (Y × Y) :=
  (e.prodCongr e).trans ((regroup X).trans (e.prodCongr e).symm)

omit [Field K] in
theorem numbered_regroup_submatrix (e : Y ≃ X × X) (T : MapOn (X × X) K) :
    (T.submatrix (e.prodCongr e) (e.prodCongr e)).submatrix (numberedRegroup e) (numberedRegroup e) =
      (regroupMap T).submatrix (e.prodCongr e) (e.prodCongr e) := by
  ext i j
  simp only [submatrix_apply,numberedRegroup,Equiv.trans_apply,Equiv.apply_symm_apply,regroupMap]

variable [Fintype X] [Fintype Y]

theorem numbered_regroup_test (e : Y ≃ X × X) (T : MapOn (X × X) K) :
    partialTrace ((T.submatrix (e.prodCongr e) (e.prodCongr e)).submatrix
      (numberedRegroup e) (numberedRegroup e)) ≠ 0 ↔ partialTrace (regroupMap T) ≠ 0 := by
  rw [numbered_regroup_submatrix]
  exact partialTrace_reindex_nonzero _ _

end Holant.Oracle.Chart.Transfer
