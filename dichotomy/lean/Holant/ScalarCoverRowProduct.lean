import Holant.ScalarCoverFibreData

/-! A product of a site's pure matrices, indexed once at the level of
the whole cover. The same pairing is used by the solver and the native
book. -/
set_option autoImplicit false
set_option maxHeartbeats 25000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open scoped Classical

def indexedPairTable {K U : Type} [CommMonoid K] (J : U → Type) (finite : ∀ u,Fintype (J u))
    (X Y R : (Σ u,J u) → Type) (read : ∀ p,R p → X p → Y p → K)
    (m : ∀ p,R p) (u : U) (s : ∀ j,X ⟨u,j⟩) (t : ∀ j,Y ⟨u,j⟩) : K :=
  let _ := finite u
  ∏ j : J u, read ⟨u,j⟩ (m ⟨u,j⟩) (s j) (t j)

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots}
  {Ω : Type} {f : Input ℂ D I} (x : Ω → ∀ v, Occupied W f v)
  (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)
  {K : Type} [CommMonoid K] (M : ∀ p : CoverPair x T, ResiduePair (K:=K) x T p)

def coverPairProduct :=
  indexedPairTable (K:=K) (U:=Ω × V) (fun u => (T u).ready.LeftOut (retained x u))
    (fun u => inferInstanceAs (Fintype ((T u).ready.LeftOut (retained x u))))
    (fun p => W.Row p.1.2 (x p.1.1 p.1.2).val p.2.val.val.1)
    (fun p => W.Row p.1.2 (x p.1.1 p.1.2).val p.2.val.val.2)
    (ResiduePair (K:=K) x T) (fun _ m i j => m i j) M

def pureLocalProduct (u : Ω × V) (z : Config (W.Row u.2 (x u.1 u.2).val)) : K :=
  coverPairProduct x T M u (fun j => z j.val.val.1) (fun j => z j.val.val.2)

end Holant.Pauli.Sites.Selection.Plan.Viewed
