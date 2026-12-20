import Holant.ResidueRegisteredPrimal
import Holant.KernelExact
import Holant.ProofSharing

/-! Padded visits in the retained primal coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed

open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Oracle.Chart.Transfer Channel.Filtration.Link
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {Ω : Type} {f : Input ℂ D I}
  {x : Ω → ∀ v, Occupied W f v} {T : ∀ u, CoverBlock (A:=A) (F:=F) x u}
  {L : Set ℂ} (book : ∀ v, Book F f L v) (p : CoverRetainedPair x T)

variable {k : Type} [Field k] (ν : Descent.Place k) (rows : IntegralRows ν book x T)

variable {pin : (Σ v,I v) ≃ C × Bool} {P : Plan pin A F} (B : P.Viewed)
  (edge : C → Equiv.Perm Ω)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))
  (hal : Aligned N.sides pin) {m : ℕ} (idx : B.KeptWire edge x ≃ Fin m)
  {A₀ : Type} (spin : ∀ e, B.numberedRetainedCarrier edge x idx e ↪ A₀)

theorem padded_read_of_primal_lift (y : CompletePairWord p) (b : Bool)
    (live : ν.reduce (rows.reg p.1 (fun i => y i.val)) ≠ 0)
    (L : Matrix (RetainedPairCarrier p false) (RetainedPairCarrier p true) ν.A)
    (primal : ∃ c : ℂ, c ≠ 0 ∧ L.map ν.A.subtype = c • fullRetainedSlice book p y) :
    Channel.Filtration.Link.Reads ν.A.subtype ν.reduce
      (B.paddedRetainedSource edge x h hal T idx spin p b)
      ((B.paddedRetainedTable edge x h hal T idx spin p b L).map ν.reduce) := by
  obtain ⟨c,_,hc⟩ := primal
  refine fullRetainedSlice_visit_padded_read book p ν rows B edge h hal
    idx spin y b c live ⟨_,?_,rfl⟩
  rw [B.paddedRetainedTable_map edge x h hal T idx spin, hc,
    B.paddedRetainedTable_smul edge x h hal T idx spin]

end Holant.Pauli.Sites.Selection.Plan.Viewed

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook

open Matrix Channel Channel.Filtration Descent Many.Restart Pauli Change
open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open Channel.Filtration.Physical (kind)
open Channel.Filtration.ReplayOp
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ} {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J) (bookExclusions D b M J E) y}
  (book : NormalBook n)

section ActualVisit

local notation "input" => n.scan.r.updated n.scan.adjusted book.original
local notation "B" => n.placement.viewed

variable (x : Unit → ∀ v, Occupied n.scan.Selection (n.scan.r.updated n.scan.adjusted book.original) v)
  (T : ∀ u, CoverBlock (A:=n.scan.diagonal) (F:=n.placement.slots) x u)
  (p : CoverRetainedPair x T) (base : CompletePairWord p)

def actualRetainedSlice : Matrix (RetainedPairCarrier p false) (RetainedPairCarrier p true) n.place.A :=
  fun i j => n.actualPrimal p.1.2 ((B).word p.1.2 (x p.1.1 p.1.2).val (fullRetainedUpdate p base i j))

set_option maxHeartbeats 1200000 in
theorem actualRetainedSlice_source :
    ∃ c : ℂ, c ≠ 0 ∧ (book.actualRetainedSlice x T p base).map n.place.A.subtype =
      c • fullRetainedSlice book.table p base := by
  as_shared_lemma =>
    obtain ⟨c,hc,e⟩ := book.actualPrimal_on_retained_slice p.1.2 (x p.1.1 p.1.2) base
    refine ⟨c,hc,Matrix.ext fun i j => ?_⟩
    have stable : ∀ l, l ∉ n.scan.Selection.retainedAt (input) p.1.2 (x p.1.1 p.1.2).val →
        fullRetainedUpdate p base i j l = base l := by
      intro l hl
      unfold fullRetainedUpdate
      exact dite_eq_right hl
    kernel_exact (e (fullRetainedUpdate p base i j) stable)

variable (edge : Fin G.edges → Equiv.Perm Unit)
  (h : ∀ q e, ((n.placement.viewed).branchNetwork (n.scan.r.updated n.scan.adjusted book.original)).label e true
    (x (edge e q) (((n.placement.viewed).branchNetwork (n.scan.r.updated n.scan.adjusted book.original)).site e true)) =
      ((n.placement.viewed).branchNetwork (n.scan.r.updated n.scan.adjusted book.original)).label e false (x q (((n.placement.viewed).branchNetwork (n.scan.r.updated n.scan.adjusted book.original)).site e false)))
  {m : ℕ} (idx : (n.placement.viewed).KeptWire edge x ≃ Fin m)
  {A₀ : Type} (spin : ∀ e, (n.placement.viewed).numberedRetainedCarrier edge x idx e ↪ A₀)
  (rows : IntegralRows n.place book.table x T)

set_option maxHeartbeats 1450000 in
theorem actualRetainedSlice_padded_read (b : Bool) (live : n.place.reduce (rows.reg p.1 (fun i => base i.val)) ≠ 0) :
    Channel.Filtration.Link.Reads n.place.A.subtype n.place.reduce
      ((B).paddedRetainedSource edge x h n.restart.aligned T idx spin p b)
      (((B).paddedRetainedTable edge x h n.restart.aligned T idx spin p b
        (book.actualRetainedSlice x T p base)).map n.place.reduce) := by
  kernel_exact (padded_read_of_primal_lift book.table p n.place rows B edge h
    n.restart.aligned idx spin base b live (book.actualRetainedSlice x T p base)
    (book.actualRetainedSlice_source x T p base))

end ActualVisit

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
