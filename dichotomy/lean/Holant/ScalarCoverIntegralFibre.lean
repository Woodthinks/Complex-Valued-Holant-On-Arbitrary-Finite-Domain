import Holant.ScalarCoverIntegralFibreLive
import Holant.ScalarCoverIntegralFibreSupport

/-! Arithmetic register tests and local factors give validity. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus PhaseFlow.Palette Oracle.Chart Quadratic.Mixed.WeylNetwork
open scoped Classical

private abbrev reduceMatrixFamily {P k : Type} [Field k] {A B : P → Type}
    (ν : Descent.Place k) (N : ∀ p,Matrix (A p) (B p) ν.A) :=
  fun p => (N p).map ν.reduce

private def mappedPair {U k K : Type} [Field k] [Field K] [Algebra k K]
    {J : U → Type} {A A' E E' : (Σ u,J u) → Type}
    (firstRead : ∀ p,A' p ≃ A p) (lastRead : ∀ p,E' p ≃ E p)
    (M : ∀ p,Matrix (A p) (E p) k) (u : U) (j : J u) : Matrix (E' ⟨u,j⟩) (A' ⟨u,j⟩) K :=
  Matrix.of fun dst src => algebraMap k K
    (M ⟨u,j⟩ (firstRead ⟨u,j⟩ src) (lastRead ⟨u,j⟩ dst))

private theorem mappedLocalProduct {U k K : Type} [Field k] [Field K] [Algebra k K]
    {R J : U → Type} [∀ u,Fintype (J u)]
    {D D' : ∀ u,R u → Type} {A A' E E' : (Σ u,J u) → Type}
    (regRead : ∀ u i,D' u i ≃ D u i)
    (firstRead : ∀ p,A' p ≃ A p) (lastRead : ∀ p,E' p ≃ E p)
    (ν : Descent.Place k) (core : IntegralRowsCore ν (fun u => ∀ i,D u i) A E)
    (M : ∀ p,Matrix (A p) (E p) k) (u : U)
    (r : ∀ i,D' u i) (x : ∀ j,A' ⟨u,j⟩) (y : ∀ j,E' ⟨u,j⟩) :
    algebraMap k K (ν.reduce (core.reg u (fun i => regRead u i (r i))) *
      ∏ j,M ⟨u,j⟩ (firstRead ⟨u,j⟩ (x j)) (lastRead ⟨u,j⟩ (y j))) =
    algebraMap k K (ν.reduce (core.reg u (fun i => regRead u i (r i)))) *
      ∏ j,mappedPair (K:=K) firstRead lastRead M u j (y j) (x j) := by
  let c := ν.reduce (core.reg u (fun i => regRead u i (r i)))
  let m (j : J u) := M ⟨u,j⟩ (firstRead ⟨u,j⟩ (x j)) (lastRead ⟨u,j⟩ (y j))
  exact (map_mul (algebraMap k K) c (∏ j,m j)).trans
    (congrArg (algebraMap k K c * ·) (map_prod (algebraMap k K) m Finset.univ))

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

variable {Γ : B.KeptWire edge x → Type} [∀ e, Fintype (Γ e)]
  (Q : ∀ e : B.KeptWire edge x, Γ e → Relay.Label (B.axisCarrier x e.val) k)
  (a : IntegralRows ν book x T)

section Solver
open Quadratic.Mixed Oracle.Chart.Weyl
attribute [local instance] portFinite portDecidable

shared_theorem integralSolverFibre_active :=
  apply_raw% (B.reducedSolverFibre_active edge x h hal T ν book Q a)
    (reduceMatrixFamily ν a.val.pure)
    (preservesPureSupport_reduction ν a.val.pure)

shared_theorem integralSolverFibre_load_support :=
  apply_raw% (B.reducedSolverFibre_load_support edge x h hal T ν book Q a)
    (reduceMatrixFamily ν a.val.pure)

variable {K : Type} [Field K] [Algebra k K]

abbrev integralRegister := (B.integralTypedFibre edge x h hal T ν book Q a).source

def readRegistered (v : Fin (B.integralRegister edge x h hal T ν book Q a).v)
    (q : State (B.integralRegister edge x h hal T ν book Q a).p (B.integralRegister edge x h hal T ν book Q a).D v) : K :=
  let Z := B.integralTypedFibre edge x h hal T ν book Q a
  let u := Z.site.symm v
  algebraMap k K (ν.reduce (a.reg u (fun i => B.fibreRegArg edge x h hal u i (Z.regWord v q i))))

/- The local test depends only on the registered source. Factor the
replacement table with the same registered coordinates as the original. -/
private abbrev LocalTable {k₀ : Type} (Z : TypedFibre k₀) :=
  ∀ u,Z.Registered u → (∀ j,Z.PairCarrier u j false) → (∀ j,Z.PairCarrier u j true) → k₀

private abbrev withLocalTable {k₀ : Type} (Z : TypedFibre k₀) (table : LocalTable Z) :
    TypedFibre k₀ :=
  { Z with data := table }

private def factorsWithLocalTable {k₀ K₀ : Type} [Field k₀] [Field K₀] [Algebra k₀ K₀]
    (Z : TypedFibre k₀) (table : LocalTable Z)
    (row : ∀ u,Z.Registered u → K₀)
    (M : ∀ u,∀ j : Z.pairs u,Matrix (Z.PairCarrier u j true) (Z.PairCarrier u j false) K₀)
    (prod : ∀ u q x y,algebraMap k₀ K₀ (table u q x y) =
      row u q * ∏ j,M u j (y j) (x j))
    (tested : ∀ v,Tested (resolution Z.source.p (Z.source.change (algebraMap k₀ K₀)) v)
      (row (Z.site.symm v) ∘ Z.regWord v)) :
    ∀ v,Fibre.LocalFactor (withLocalTable Z table).fibre K₀ v :=
  fun v => (withLocalTable Z table).localFactor v (row (Z.site.symm v))
    (M (Z.site.symm v)) (prod (Z.site.symm v)) (tested v)

private theorem validityWithLocalTable {k₀ K₀ : Type} [Field k₀] [Field K₀] [Algebra k₀ K₀]
    (Z : TypedFibre k₀) (table : LocalTable Z) {d w : ℕ}
    (bounds : (withLocalTable Z table).fibre.Bounded d w)
    (packets : ∀ e,Source.EdgeCertificate Z.source K₀ e)
    (active : ∀ i, ∃ z,Channel.Filtration.Rigid.Pieces.head
      ((withLocalTable Z table).fibre.data i) z ≠ 0)
    (factors : ∀ v,Fibre.LocalFactor (withLocalTable Z table).fibre K₀ v) :
    (withLocalTable Z table).fibre.Valid d w K₀ :=
  Fibre.valid_of_relay bounds packets active factors

/- Diagonal weights on the pure legs leave the register and all of its
arithmetic tests unchanged. Only preservation of live entries is needed. -/
shared_theorem reducedSolverFibre_valid (M : ∀ p : CoverPair x T, ResiduePair (K:=k) x T p)
    (keep : apply_raw% (PreservesPureSupport ν a.val.pure) M)
    {w : ℕ} (width : ∀ v, Fintype.card (W.Positions v) ≤ w)
    (edgeCert : ∀ e, Source.EdgeCertificate (B.integralRegister edge x h hal T ν book Q a) K e)
    (test : ∀ v, Tested (resolution (B.integralRegister edge x h hal T ν book Q a).p
      ((B.integralRegister edge x h hal T ν book Q a).change (algebraMap k K)) v)
      (B.readRegistered edge x h hal T ν book Q a v)) :=
  let bounds := B.solverFibre_bounded edge x h hal T Q (fun u y => ν.reduce (a.reg u y)) M width
  let active := (apply_raw% (B.reducedSolverFibre_active edge x h hal T ν book Q a) M keep)
  let Z := B.integralTypedFibre edge x h hal T ν book Q a
  let table := B.fibreLocalData edge x h hal T (fun u y => ν.reduce (a.reg u y)) M
  let pair := (apply_raw% (mappedPair (U:=Ω × V) (k:=k) (K:=K)
      (J:=fun u => (T u).ready.LeftOut (retained x u))
      (B.pureFirstArg edge x h hal T) (B.pureLastArg edge x h hal T)) M)
  let product := (apply_raw% (mappedLocalProduct (U:=Ω × V) (k:=k) (K:=K)
      (R:=fun u => ↥(retained x u)) (J:=fun u => (T u).ready.LeftOut (retained x u))
      (B.fibreRegArg edge x h hal) (B.pureFirstArg edge x h hal T)
      (B.pureLastArg edge x h hal T) ν) a.val M)
  let factors := (apply_raw% (factorsWithLocalTable (K₀:=K) Z) table
    (fun (u : Ω × V) (z : ∀ i : retained x u,
        B.axisCarrier x (B.fibreKeptEnds edge x h hal ⟨u,i⟩).1.val) =>
      algebraMap k K (ν.reduce (a.reg u (fun i => B.fibreRegArg edge x h hal u i (z i)))))
    pair product test)
  apply_raw% (validityWithLocalTable (K₀:=K) Z) table (Fintype.card D) w
    bounds edgeCert active factors

/- The actual normalized cover rows form a solver fibre once their
descended register packets pass the arithmetic tests at the same indices. -/
shared_theorem integralSolverFibre_valid :=
  apply_raw% (B.reducedSolverFibre_valid edge x h hal T ν book Q)
    a K (inferInstance : Field K) (inferInstance : Algebra k K)
    (reduceMatrixFamily ν a.val.pure)
    (preservesPureSupport_reduction ν a.val.pure)

end Solver

end Holant.Pauli.Sites.Selection.Plan.Viewed
