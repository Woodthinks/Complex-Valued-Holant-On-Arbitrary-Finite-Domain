import Holant.ScalarCoverRegisteredLifts
import Holant.ScalarCoverSplitData

/-! Number the retained physical wires and transport their local register
rows and retained-pair slices by the same coordinate maps. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed)
  {Ω : Type} {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied W f v)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))
  (hal : Aligned N.sides pin) (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)
  {m : ℕ} (idx : B.KeptWire edge x ≃ Fin m)
  {k : Type} [Field k] (ν : Descent.Place k)
  (reg : IntegralRetainedTable ν x)

abbrev numberedRetainedCarrier (i : Fin m) := B.axisCarrier x (idx.symm i).val

def numberedRetainedEnds : (Σ u, ↥(retained x u)) ≃ Fin m × Bool :=
  (B.fibreKeptEnds edge x h hal).trans (idx.prodCongr (Equiv.refl Bool))

def numberedRetainedPairs : CoverFreeTip x T ⊕ (CoverRetainedPair x T × Bool) ≃ Fin m × Bool :=
  (retainedPairRoster x T).trans (B.numberedRetainedEnds edge x h hal idx)

def numberedRetainedRead (u : Ω × V) (i : retained x u) :
    B.numberedRetainedCarrier edge x idx (B.numberedRetainedEnds edge x h hal idx ⟨u,i⟩).1 ≃
      W.Row u.2 (x u.1 u.2).val i.val :=
  (Equiv.cast (congrArg (fun e : B.KeptWire edge x => B.axisCarrier x e.val)
    (idx.symm_apply_apply (B.fibreKeptEnds edge x h hal ⟨u,i⟩).1))).trans (B.fibreRegArg edge x h hal u i)

abbrev numberWord (u : Ω × V) :=
  ∀ i : retained x u, B.numberedRetainedCarrier edge x idx (B.numberedRetainedEnds edge x h hal idx ⟨u,i⟩).1

def numberedRetainedRow (u : Ω × V) (a : B.numberWord edge x h hal idx u) : k :=
  ν.reduce (reg u (fun i => B.numberedRetainedRead edge x h hal idx u i (a i)))

private theorem reindex_letter {E : Type} {Y : E → Type} (y : ∀ e, Y e) {a b : E} (e : a = b) :
    Equiv.cast (congrArg Y e) (y a) = y b := by
  subst b
  rfl

theorem numberedRetainedRead_coord (y : B.KeptWord edge x) (u : Ω × V) (i : retained x u) :
    B.numberedRetainedRead edge x h hal idx u i
      (y (idx.symm (B.numberedRetainedEnds edge x h hal idx ⟨u,i⟩).1)) = B.keptRow edge x h hal y u i := by
  let d := (B.fibreKeptEnds edge x h hal ⟨u,i⟩).1
  let e := (B.keptEnds edge x h hal ⟨u,i⟩).1
  let g := B.keptWireAt edge x h hal u i
  have hd : d = e := B.fibreKeptEnds_first edge x h hal u i
  have hg : e = g := Subtype.ext (B.keptArg_index edge x h hal u i)
  have h₀ := congrArg (B.fibreRegArg edge x h hal u i) (reindex_letter y (idx.symm_apply_apply d))
  have h₁ := congrArg (B.keptArg edge x h hal u i) (reindex_letter y hd)
  have h₂ := congrArg (B.axisRead edge x h u i.val).symm (reindex_letter y hg)
  exact h₀.trans (h₁.trans h₂)

section Value

variable [Fintype Ω] [DecidableEq Ω]

theorem numberedRetainedValue_eq :
    (∑ y : B.KeptWord edge x,∏ u : Ω × V, ν.reduce (reg u (B.keptRow edge x h hal y u))) =
      ∑ y : ∀ e, B.numberedRetainedCarrier edge x idx e,
        ∏ u : Ω × V, B.numberedRetainedRow edge x h hal idx ν reg u
          (fun i => y (B.numberedRetainedEnds edge x h hal idx ⟨u,i⟩).1) := by
  apply Fintype.sum_equiv (Equiv.piCongrLeft' (fun e : B.KeptWire edge x => B.axisCarrier x e.val) idx)
  intro y
  refine Finset.prod_congr rfl fun u _ => ?_
  exact congrArg (ν.reduce ∘ reg u) (funext fun i => (B.numberedRetainedRead_coord edge x h hal idx y u i).symm)

omit [DecidableEq Ω] in
theorem retainedBases_of_support (support : (∑ y : ∀ e, B.numberedRetainedCarrier edge x idx e,
    ∏ u : Ω × V, B.numberedRetainedRow edge x h hal idx ν reg u
      (fun i => y (B.numberedRetainedEnds edge x h hal idx ⟨u,i⟩).1)) ≠ 0) :
    ∃ base : ∀ p : CoverRetainedPair x T, RetainedPairWord p,
      ∀ p, ν.reduce (reg p.1 (base p)) ≠ 0 := by
  obtain ⟨y,_,hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero support
  refine ⟨fun p i => B.numberedRetainedRead edge x h hal idx p.1 i
    (y (B.numberedRetainedEnds edge x h hal idx ⟨p.1,i⟩).1),?_⟩
  intro p
  exact Finset.prod_ne_zero_iff.mp hy p.1 (Finset.mem_univ _)

end Value

abbrev orientedRetainedPort (p : CoverRetainedPair x T) (b c : Bool) : retained x p.1 :=
  retainedPairPort x T p (if c then !b else b)

def numberedRetainedMatrix (p : CoverRetainedPair x T) (base : RetainedPairWord p) (b : Bool) :
    Matrix
      (B.numberedRetainedCarrier edge x idx
        (B.numberedRetainedEnds edge x h hal idx ⟨p.1,orientedRetainedPort x T p b false⟩).1)
      (B.numberedRetainedCarrier edge x idx
        (B.numberedRetainedEnds edge x h hal idx ⟨p.1,orientedRetainedPort x T p b true⟩).1) k :=
  let M := (retainedSlice ν reg p base).map ν.reduce
  let a := B.numberedRetainedRead edge x h hal idx p.1 (retainedPairPort x T p false)
  let c := B.numberedRetainedRead edge x h hal idx p.1 (retainedPairPort x T p true)
  match b with
  | false => M.submatrix a c
  | true => (M.submatrix a c)ᵀ

theorem numberedRetainedMatrix_cut (shape : RetainedSource (T:=T) ν reg) (p : CoverRetainedPair x T) (base : RetainedPairWord p)
    (live : ν.reduce (reg p.1 base) ≠ 0) (b : Bool)
    (a c : B.numberWord edge x h hal idx p.1)
    (same : ∀ i, (∀ t, i ≠ orientedRetainedPort x T p b t) → a i = c i) :
    let M := B.numberedRetainedMatrix edge x h hal T idx ν reg p base b
    let row := B.numberedRetainedRow edge x h hal idx ν reg p.1
    row a * M (c (orientedRetainedPort x T p b false)) (c (orientedRetainedPort x T p b true)) =
      row c * M (a (orientedRetainedPort x T p b false)) (a (orientedRetainedPort x T p b true)) := by
  let read (i : retained x p.1) := B.numberedRetainedRead edge x h hal idx p.1 i
  have e := retainedSlice_cut ν reg p shape base live (fun i => read i (a i)) (fun i => read i (c i))
    (fun i hi => congrArg (read i) (same i (by
      intro j
      exact hi (if j then !b else b))))
  cases b <;> exact e

theorem numberedRetainedMatrix_live (p : CoverRetainedPair x T) (base : RetainedPairWord p)
    (live : ν.reduce (reg p.1 base) ≠ 0) (b : Bool) :
    ∃ i j, B.numberedRetainedMatrix edge x h hal T idx ν reg p base b i j ≠ 0 := by
  let M := (retainedSlice ν reg p base).map ν.reduce
  obtain ⟨i,j,hj⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra! z
    exact retainedSlice_live ν reg p base live (Matrix.ext z)
  let a := B.numberedRetainedRead edge x h hal idx p.1 (retainedPairPort x T p false)
  let c := B.numberedRetainedRead edge x h hal idx p.1 (retainedPairPort x T p true)
  have he : M (a (a.symm i)) (c (c.symm j)) ≠ 0 := by
    rwa [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  cases b
  · exact ⟨a.symm i,c.symm j,he⟩
  · exact ⟨c.symm j,a.symm i,he⟩

end Holant.Pauli.Sites.Selection.Plan.Viewed
