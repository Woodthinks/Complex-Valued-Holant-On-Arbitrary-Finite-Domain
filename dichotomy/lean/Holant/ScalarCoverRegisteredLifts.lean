import Holant.ScalarCoverRegisteredTables

/-! The residue coefficient of each retained physical pair can be read
as a slice of the stored integral registered row. -/

set_option autoImplicit false
set_option maxHeartbeats 100000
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
  {A : W.Diagonal r} {F : W.Slots} {Ω : Type} {f : Input ℂ D I} {k : Type} [Field k]
  {x : Ω → ∀ v, Occupied W f v} {T : ∀ u, CoverBlock (A:=A) (F:=F) x u}

variable (ν : Descent.Place k) (reg : IntegralRetainedTable ν x) (p : CoverRetainedPair x T)

omit [DecidableEq D] in
theorem retainedSlice_live (base : RetainedPairWord p) (live : ν.reduce (reg p.1 base) ≠ 0) :
    (retainedSlice ν reg p base).map ν.reduce ≠ 0 := by
  rcases p with ⟨u,p⟩
  let R := W.compatibleSet f u.2 (x u.1 u.2).val (T u).ready
  exact R.keptSlice_live_map p ν.reduce (reg u) base live

omit [DecidableEq D] in
theorem retainedSlice_cut (shape : RetainedSource (T:=T) ν reg)
    (base : RetainedPairWord p) (live : ν.reduce (reg p.1 base) ≠ 0)
    (a b : RetainedPairWord p) (same : ∀ i, (∀ t, i ≠ retainedPairPort x T p t) → a i = b i) :
    let M := (retainedSlice ν reg p base).map ν.reduce
    ν.reduce (reg p.1 a) * M (b (retainedPairPort x T p false)) (b (retainedPairPort x T p true)) =
      ν.reduce (reg p.1 b) * M (a (retainedPairPort x T p false)) (a (retainedPairPort x T p true)) := by
  rcases p with ⟨u,p⟩
  obtain ⟨c,_,hc⟩ := shape u
  have hbase : (reg u base : ℂ) ≠ 0 := by
    intro e
    exact live (by rw [show reg u base = 0 from Subtype.ext e,map_zero])
  let R := W.compatibleSet f u.2 (x u.1 u.2).val (T u).ready
  exact R.keptSlice_cut_reduce p (T u).Q (T u).z (fun i => (rowFrame F u.2 (x u.1 u.2).val i).val)
    ν.A.subtype Subtype.val_injective ν.reduce (reg u) (funext hc) base hbase a b same

end Holant.Pauli.Sites.Selection.Plan.Viewed
