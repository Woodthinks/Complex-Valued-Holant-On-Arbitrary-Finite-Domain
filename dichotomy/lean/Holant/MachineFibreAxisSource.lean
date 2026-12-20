import Holant.MachineFibreAxisSpin
import Holant.MachineFibreMatrixPadding
import Holant.MachineFibreReadWeights
import Holant.ScalarCoverRegisteredNativeRead

/-! The retained source uses the two local row embeddings. This description is independent of the retained-wire permutation. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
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



open Oracle.Transfer.RegisteredCycle Channel.Filtration.Link

def directedRetainedPair (p : CoverRetainedPair x T) (b : Bool) :
    Matrix (RetainedPairCarrier p b) (RetainedPairCarrier p (!b)) ℂ :=
  match b with
  | false => physicalRetainedPair p
  | true => (physicalRetainedPair p)ᵀ

private theorem pad_reindex {X Y U V Z : Type} (l : X ↪ Z) (r : Y ↪ Z)
    (f : U ≃ X) (g : V ≃ Y) (M : Matrix X Y ℂ)
    {l' : U ↪ Z} {r' : V ↪ Z}
    (hl : f.toEmbedding.trans l = l') (hr : g.toEmbedding.trans r = r') :
    padPair l' r' (M.submatrix f g) = padPair l r M := by
  subst l'
  subst r'
  exact padPair_retype l r f g M

theorem padded_axis_source (p : CoverRetainedPair x T) (b : Bool) :
    B.paddedRetainedSource edge x h hal T idx (B.keptSpin edge x idx) p b =
      padPair (B.rowSpin edge x h p.1 (retainedPairPort x T p b).val)
        (B.rowSpin edge x h p.1 (retainedPairPort x T p (!b)).val)
        (directedRetainedPair x T p b) := by
  let t := retainedPairPort x T p
  let z (b : Bool) := B.rowSpin edge x h p.1 (t b).val
  let a (b : Bool) := B.numberedRetainedRead edge x h hal idx p.1 (t b)
  have same := pad_reindex (z b) (z (!b)) (a b) (a (!b)) (directedRetainedPair x T p b)
    (B.keptSpin_slot edge x h hal idx p.1 (t b)) (B.keptSpin_slot edge x h hal idx p.1 (t (!b)))
  cases b <;> exact same

theorem read_padded_matrix {R L K X Y Z : Type} [CommRing R] [Field L] [Field K]
    {φ : R →+* L} {ρ : R →+* K} {M : Matrix X Y L} {N : Matrix X Y K}
    (u : X ↪ Z) (v : Y ↪ Z) (read : Channel.Filtration.Link.Reads φ ρ M N) :
    Channel.Filtration.Link.Reads φ ρ (padPair u v M) (padPair u v N) := by
  obtain ⟨H,c,old,new⟩ := read
  refine ⟨padPair u v H,c,?_,?_⟩
  · rw [padPair_map,old,padPair_smul]
  · rw [padPair_map,new]

end Holant.Pauli.Sites.Selection.Plan.Viewed
