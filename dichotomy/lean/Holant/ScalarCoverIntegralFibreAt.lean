import Holant.ScalarCoverIntegralReduced
import Holant.ScalarCoverIntegralPointFactor
import Holant.ScalarCoverFibre
import Holant.ScalarCoverIntegralFibreData
import Holant.ExplicitApplication
import Holant.KernelExact
import Holant.SharedTheorem

/-! Integral cover rows yield live numbered solver fibres. The register
tests and the pure pair tables give the solver its local factors. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus PhaseFlow.Palette Oracle.Chart Quadratic.Mixed.WeylNetwork
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed)
  {Ω : Type} [Fintype Ω] {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied W f v)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))
  (hal : Aligned N.sides pin) (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)
  {k : Type} [Field k] (ν : Descent.Place k) {L : Set ℂ} (book : ∀ v, Book F f L v)

variable (a : IntegralRows ν book x T)

private theorem factor_has_live_row {K R J : Type} [Field K] [Fintype J]
    {D D' : R → Type} {A A' E E' : J → Type}
    (regRead : ∀ i, D' i ≃ D i) (firstRead : ∀ j, A' j ≃ A j) (lastRead : ∀ j, E' j ≃ E j)
    (reg : (∀ i, D i) → K) (pair : ∀ j, A j → E j → K)
    (r : ∀ i, D i) (s : ∀ j, A j) (t : ∀ j, E j)
    (hr : reg r ≠ 0) (hp : ∀ j, pair j (s j) (t j) ≠ 0) :
    ∃ (r' : ∀ i, D' i) (s' : ∀ j, A' j) (t' : ∀ j, E' j),
      reg (fun i => regRead i (r' i)) * ∏ j, pair j (firstRead j (s' j)) (lastRead j (t' j)) ≠ 0 := by
  refine ⟨fun i => (regRead i).symm (r i),fun j => (firstRead j).symm (s j),
    fun j => (lastRead j).symm (t j),?_⟩
  simpa only [Equiv.apply_symm_apply] using
    mul_ne_zero hr (Finset.prod_ne_zero_iff.mpr fun j _ => hp j)

private theorem transported_live_row {K Y R J : Type} [Field K] [Fintype J]
    {D D' : R → Type} {A A' E E' : J → Type}
    (regRead : ∀ i, D' i ≃ D i) (firstRead : ∀ j, A' j ≃ A j) (lastRead : ∀ j, E' j ≃ E j)
    (reg : (∀ i, D i) → K) (pair : ∀ j, A j → E j → K)
    (r : Y → ∀ i, D i) (s : Y → ∀ j, A j) (t : Y → ∀ j, E j)
    (source : (∀ i, D i) → ℂ) (entry : ∀ j, A j → E j → ℂ) (g : Y → ℂ)
    (live : ∃ y, g y ≠ 0) (agree : ∀ y, g y = source (r y) * ∏ j, entry j (s y j) (t y j))
    (hr : ∀ u, source u ≠ 0 → reg u ≠ 0)
    (hp : ∀ j a b, entry j a b ≠ 0 → pair j a b ≠ 0) :
    ∃ (r' : ∀ i, D' i) (s' : ∀ j, A' j) (t' : ∀ j, E' j),
      reg (fun i => regRead i (r' i)) * ∏ j, pair j (firstRead j (s' j)) (lastRead j (t' j)) ≠ 0 := by
  obtain ⟨y,hy⟩ := live
  have hprod := (agree y).symm.trans_ne hy
  have hpair := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hprod)
  exact factor_has_live_row regRead firstRead lastRead reg pair (r y) (s y) (t y)
    (hr _ (left_ne_zero_of_mul hprod)) (fun j => hp j _ _ (hpair j (Finset.mem_univ _)))

/-- Transport every local witness using the same endpoint equivalences
as the solver. The integral table supplies both nonvanishing implications. -/
private theorem transported_live_rows {U K : Type} [Field K]
    {Y R J : U → Type} [∀ u,Fintype (J u)]
    {D D' : ∀ u,R u → Type} {A A' E E' : (Σ u,J u) → Type}
    (regRead : ∀ u i,D' u i ≃ D u i)
    (firstRead : ∀ p,A' p ≃ A p) (lastRead : ∀ p,E' p ≃ E p)
    (r : ∀ u,Y u → ∀ i,D u i) (s : ∀ u,Y u → ∀ j,A ⟨u,j⟩)
    (t : ∀ u,Y u → ∀ j,E ⟨u,j⟩)
    (ν : Descent.Place K) (g : ∀ u,Y u → ℂ) (live : ∀ u,∃ y,g u y ≠ 0)
    (core : IntegralRowsCore ν (fun u => ∀ i,D u i) A E)
    (M : ∀ p,Matrix (A p) (E p) K)
    (keep : ∀ p i j,ν.reduce (core.pure p i j) ≠ 0 → M p i j ≠ 0)
    (agree : ∀ u y,g u y = ν.A.subtype (core.reg u (r u y)) *
      ∏ j,ν.A.subtype (core.pure ⟨u,j⟩ (s u y j) (t u y j)))
    (u : U) :
    ∃ (r' : ∀ i,D' u i) (s' : ∀ j,A' ⟨u,j⟩) (t' : ∀ j,E' ⟨u,j⟩),
      ν.reduce (core.reg u (fun i => regRead u i (r' i))) *
        ∏ j,M ⟨u,j⟩ (firstRead ⟨u,j⟩ (s' j)) (lastRead ⟨u,j⟩ (t' j)) ≠ 0 :=
  transported_live_row (Y:=Y u) (R:=R u) (J:=J u)
    (D:=D u) (D':=D' u) (A:=fun j => A ⟨u,j⟩) (A':=fun j => A' ⟨u,j⟩)
    (E:=fun j => E ⟨u,j⟩) (E':=fun j => E' ⟨u,j⟩)
    (regRead u) (fun j => firstRead ⟨u,j⟩) (fun j => lastRead ⟨u,j⟩)
    (fun z => ν.reduce (core.reg u z)) (fun j i l => M ⟨u,j⟩ i l)
    (r u) (s u) (t u) (fun z => ν.A.subtype (core.reg u z))
    (fun j i l => ν.A.subtype (core.pure ⟨u,j⟩ i l)) (g u) (live u) (agree u)
    (core.reg_live u) (fun j i l nz => keep ⟨u,j⟩ i l (core.pure_live ⟨u,j⟩ i l nz))

set_option maxHeartbeats 1250000 in
shared_theorem localFibre_active (M : ∀ p : CoverPair x T, ResiduePair (K:=k) x T p)
    (keep : ∀ p i j, ν.reduce (a.pure p i j) ≠ 0 → M p i j ≠ 0)
    (u : Ω × V) :=
  show ∃ r s t, B.fibreLocalData edge x h hal T (fun v y => ν.reduce (a.reg v y)) M u r s t ≠ 0 from by
    kernel_exact (apply_raw%
      (transported_live_rows (U:=Ω × V)
        (Y:=fun v => Config (W.Row v.2 (x v.1 v.2).val))
        (R:=fun v => ↥(retained x v)) (J:=fun v => (T v).ready.LeftOut (retained x v))
        (B.fibreRegArg edge x h hal) (B.pureFirstArg edge x h hal T)
        (B.pureLastArg edge x h hal T)
        (fun _ z i => z i.val) (fun _ z j => z j.val.val.1) (fun _ z j => z j.val.val.2)
        ν (fun v => (book v.2).g (x v.1 v.2))
        (fun v => (book v.2).nonzero_row (x v.1 v.2)))
      a.val M keep a.point_factor u)

end Holant.Pauli.Sites.Selection.Plan.Viewed
