import Holant.ScalarCoverSplitData
import Holant.MachineWeylReindex

/-! Independent numberings of the sheets, retained ports, and retained
wires turn the registered cover sum into the mixed register incidence. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus Quadratic.Mixed
open scoped Classical
attribute [local instance] portFinite portDecidable

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed)
  {Ω : Type} [Fintype Ω] [DecidableEq Ω] {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied W f v)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))
  (hal : Aligned N.sides pin)
  {v n : ℕ} {shape : Fin v → ℕ}
  (sites : Fin v ≃ Ω × V) (positions : ∀ a, Fin (shape a) ≃ ↥(retained x (sites a)))
  (wires : B.KeptWire edge x ≃ Fin n)

def registeredWiring : Quadratic.Mixed.Wiring shape n :=
  ((Equiv.sigmaCongr sites positions).trans (B.keptEnds edge x h hal)).trans
    (Equiv.sigmaCongrLeft (β := fun _ : Fin n => Bool) wires)

abbrev registeredCarrier (i : Fin n) : Type := B.axisCarrier x (wires.symm i).val

omit [Fintype Ω] [DecidableEq Ω] in
theorem keptEnds_wireAt (u : Ω × V) (i : retained x u) :
    (B.keptEnds edge x h hal ⟨u,i⟩).1 = B.keptWireAt edge x h hal u i := by
  apply Subtype.ext
  simp only [keptEnds,keptWireAt,Equiv.trans_apply,Equiv.coe_fn_mk,Equiv.subtypeEquiv_apply]

def registeredSlot (a : Fin v) (j : Fin (shape a)) :
    W.Row (sites a).2 (x (sites a).1 (sites a).2).val (positions a j).val ≃
      Quadratic.Mixed.Port (B.registeredWiring edge x h hal sites positions wires) (B.registeredCarrier edge x wires) a j :=
  let e := (B.keptEnds edge x h hal ⟨sites a,positions a j⟩).1
  let c := (wires.symm_apply_apply e).trans (B.keptEnds_wireAt edge x h hal (sites a) (positions a j))
  (B.axisRead edge x h (sites a) (positions a j).val).trans
    (Equiv.cast (congrArg (fun w : B.KeptWire edge x => B.axisCarrier x w.val) c.symm))

def registeredRowsEquiv (a : Fin v) :
    Slice (W.Row (sites a).2 (x (sites a).1 (sites a).2).val) (retained x (sites a)) ≃
      Quadratic.Mixed.State (B.registeredWiring edge x h hal sites positions wires) (B.registeredCarrier edge x wires) a :=
  Oracle.Chart.Weyl.positions (positions a) (B.registeredSlot edge x h hal sites positions wires a)

abbrev registeredRead (a : Fin v)
    (u : Quadratic.Mixed.State (B.registeredWiring edge x h hal sites positions wires) (B.registeredCarrier edge x wires) a) :
    Slice (W.Row (sites a).2 (x (sites a).1 (sites a).2).val) (retained x (sites a)) :=
  (B.registeredRowsEquiv edge x h hal sites positions wires a).symm u

omit [Fintype Ω] [DecidableEq Ω] in
theorem registeredRead_equiv (a : Fin v)
    (u : Quadratic.Mixed.State (B.registeredWiring edge x h hal sites positions wires) (B.registeredCarrier edge x wires) a) :
    B.registeredRead edge x h hal sites positions wires a u =
      (B.registeredRowsEquiv edge x h hal sites positions wires a).symm u := rfl

def registeredKet (s : ∀ u : Ω × V,
    Slice (W.Row u.2 (x u.1 u.2).val) (retained x u) → ℂ)
    (a : Fin v) (u : Quadratic.Mixed.State (B.registeredWiring edge x h hal sites positions wires)
      (B.registeredCarrier edge x wires) a) : ℂ :=
  s (sites a) (B.registeredRead edge x h hal sites positions wires a u)

omit [Fintype Ω] [DecidableEq Ω] in
theorem registeredRead_apply (y : B.KeptWord edge x) (a : Fin v) :
    B.registeredRead edge x h hal sites positions wires a
      (Quadratic.Mixed.read (B.registeredWiring edge x h hal sites positions wires)
        (fun e => y (wires.symm e)) a) =
      B.keptRow edge x h hal y (sites a) := by
  apply (B.registeredRowsEquiv edge x h hal sites positions wires a).injective
  rw [registeredRead_equiv,Equiv.apply_symm_apply]
  funext j
  let e := (B.keptEnds edge x h hal ⟨sites a,positions a j⟩).1
  have aux (u v : B.KeptWire edge x) (he : u = v) :
      Equiv.cast (congrArg (fun w : B.KeptWire edge x => B.axisCarrier x w.val) he) (y u) = y v := by
    subst v
    rfl
  have hc : B.keptWireAt edge x h hal (sites a) (positions a j) = wires.symm (wires e) :=
    (B.keptEnds_wireAt edge x h hal (sites a) (positions a j)).symm.trans (wires.symm_apply_apply e).symm
  change y (wires.symm (wires e)) = Equiv.cast
    (congrArg (fun w : B.KeptWire edge x => B.axisCarrier x w.val) hc)
    (B.axisRead edge x h (sites a) (positions a j).val
      ((B.axisRead edge x h (sites a) (positions a j).val).symm (y (B.keptWireAt edge x h hal (sites a) (positions a j)))))
  let r := B.axisRead edge x h (sites a) (positions a j).val
  let z := y (B.keptWireAt edge x h hal (sites a) (positions a j))
  let U := Equiv.cast (congrArg (fun w : B.KeptWire edge x => B.axisCarrier x w.val) hc)
  change y (wires.symm (wires e)) = U (r (r.symm z))
  exact (aux _ _ hc).symm.trans (congrArg U (r.apply_symm_apply z).symm)

theorem kept_sum_eq_eval (s : ∀ u : Ω × V,
    Slice (W.Row u.2 (x u.1 u.2).val) (retained x u) → ℂ) :
    B.keptSum edge x h hal s =
      Quadratic.Mixed.eval (B.registeredWiring edge x h hal sites positions wires)
        (B.registeredKet edge x h hal sites positions wires s) := by
  unfold keptSum Quadratic.Mixed.eval Quadratic.Mixed.term
  apply Fintype.sum_equiv (Equiv.piCongrLeft' (fun e : B.KeptWire edge x => B.axisCarrier x e.val) wires)
  intro y
  symm
  apply Fintype.prod_equiv sites
  intro a
  exact congrArg (s (sites a)) (B.registeredRead_apply edge x h hal sites positions wires y a)


end Holant.Pauli.Sites.Selection.Plan.Viewed
