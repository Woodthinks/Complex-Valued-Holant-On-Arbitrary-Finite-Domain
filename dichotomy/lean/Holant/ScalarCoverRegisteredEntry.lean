import Holant.ScalarCoverRegisteredLifts
import Holant.MachineRouteIntegralPrimal

/-! The computed primal line agrees with the live retained slice after
specialization. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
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
theorem retainedSlice_source (shape : RetainedSource (T:=T) ν reg)
    (base : RetainedPairWord p) (live : ν.reduce (reg p.1 base) ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ (retainedSlice ν reg p base).map ν.A.subtype = c • physicalRetainedPair p := by
  rcases p with ⟨u,p⟩
  obtain ⟨c,_,hc⟩ := shape u
  have hbase : (reg u base : ℂ) ≠ 0 := by
    intro e
    exact live (by rw [show reg u base = 0 from Subtype.ext e,map_zero])
  let R := W.compatibleSet f u.2 (x u.1 u.2).val (T u).ready
  exact R.keptSlice_source p (T u).Q (T u).z (fun i => (rowFrame F u.2 (x u.1 u.2).val i).val)
    ν.A.subtype (reg u) (funext hc) base hbase

omit [DecidableEq D] in
theorem retainedSlice_projective_read (shape : RetainedSource (T:=T) ν reg)
    (base : RetainedPairWord p) (live : ν.reduce (reg p.1 base) ≠ 0)
    {M : Matrix (RetainedPairCarrier p false) (RetainedPairCarrier p true) k}
    (read : Channel.Filtration.Link.Reads ν.A.subtype ν.reduce (physicalRetainedPair p) M) (hM : M ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ M = c • (retainedSlice ν reg p base).map ν.reduce := by
  obtain ⟨a,_,ha⟩ := retainedSlice_source ν reg p shape base live
  exact read.projective_of_lift ⟨retainedSlice ν reg p base,ha,rfl⟩ ⟨a,rfl⟩ hM
    (retainedSlice_live ν reg p base live)

omit [DecidableEq D] in
theorem retainedSlice_projective_read_reverse (shape : RetainedSource (T:=T) ν reg)
    (base : RetainedPairWord p) (live : ν.reduce (reg p.1 base) ≠ 0)
    {M : Matrix (RetainedPairCarrier p true) (RetainedPairCarrier p false) k}
    (read : Channel.Filtration.Link.Reads ν.A.subtype ν.reduce (physicalRetainedPair p)ᵀ M) (hM : M ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ M = c • ((retainedSlice ν reg p base).map ν.reduce)ᵀ := by
  have hM' : Mᵀ ≠ 0 := fun h => hM (Matrix.transpose_injective (h.trans Matrix.transpose_zero.symm))
  have read' : Channel.Filtration.Link.Reads ν.A.subtype ν.reduce (physicalRetainedPair p) Mᵀ := by
    simpa only [Matrix.transpose_transpose] using read.transpose
  obtain ⟨c,hc,e⟩ := retainedSlice_projective_read ν reg p shape base live read' hM'
  exact ⟨c,hc,by simpa only [Matrix.transpose_transpose,Matrix.transpose_smul] using congrArg Matrix.transpose e⟩

end Holant.Pauli.Sites.Selection.Plan.Viewed
