import Holant.ScalarCoverRegisteredNativeRead
import Holant.KernelExact
import Holant.ExplicitApplication
import Holant.ScalarCoverRelays

/-! On a retained visit, the source matrix read by the numerical
guide is the same physical two-port matrix cut out of the book. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed

open Matrix Channel Cook.Directed Change Slot.Array Many.Local Oracle.Tour
open Oracle.Transfer.RegisteredCycle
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
  {A₀ : Type} (spin : ∀ e, B.numberedRetainedCarrier edge x idx e ↪ A₀)

def retainedAxisRead (u : Ω × V) (i : retained x u) :
    B.numberedRetainedCarrier edge x idx (B.numberedRetainedEnds edge x h hal idx ⟨u,i⟩).1 ≃
      B.axisCarrier x (B.axisPin edge ⟨u,i.val⟩).1 :=
  let d := (B.fibreKeptEnds edge x h hal ⟨u,i⟩).1
  let carrier := fun e : B.KeptWire edge x => B.axisCarrier x e.val
  ((Equiv.cast (congrArg carrier (idx.symm_apply_apply d))).trans
    (Equiv.cast (congrArg carrier (B.fibreKeptEnds_first edge x h hal u i)))).trans
      (Equiv.cast (congrArg (B.axisCarrier x) (B.keptArg_index edge x h hal u i)))

theorem numberedRetainedRead_apply (u : Ω × V) (i : retained x u)
    (z : B.numberedRetainedCarrier edge x idx (B.numberedRetainedEnds edge x h hal idx ⟨u,i⟩).1) :
    B.numberedRetainedRead edge x h hal idx u i z =
      (B.axisRead edge x h u i.val).symm (B.retainedAxisRead edge x h hal idx u i z) := rfl

private theorem padded_reverse {L R X Y P : Type} (l : L ↪ P) (r : R ↪ P)
    (a : L ≃ X) (b : R ≃ Y) {U : Matrix X Y ℂ} {V : Matrix Y X ℂ}
    (flip : V = Uᵀ) :
    padPair r l (U.submatrix a b)ᵀ = padPair r l (V.submatrix b a) := by
  subst V
  rfl

theorem paddedRetainedSource_axis (p : CoverRetainedPair x T) (b : Bool) :
    let wire := B.numberedRetainedEnds edge x h hal idx
    let left := retainedPairPort x T p b
    let right := retainedPairPort x T p (!b)
    let r₀ := B.retainedAxisRead edge x h hal idx p.1 left
    let r₁ := B.retainedAxisRead edge x h hal idx p.1 right
    B.paddedRetainedSource edge x h hal T idx spin p b =
      padPair (spin (wire ⟨p.1,left⟩).1) (spin (wire ⟨p.1,right⟩).1)
        ((B.pairAxisOf edge x h p.1 (T p.1) p.2.val b).submatrix r₀ r₁) := by
  let wire := B.numberedRetainedEnds edge x h hal idx
  let left := retainedPairPort x T p false
  let right := retainedPairPort x T p true
  let L := spin (wire ⟨p.1,left⟩).1
  let R := spin (wire ⟨p.1,right⟩).1
  cases b
  · kernel_exact (Eq.refl (B.paddedRetainedSource edge x h hal T idx spin p false))
  · let r₀ := B.retainedAxisRead edge x h hal idx p.1 left
    let r₁ := B.retainedAxisRead edge x h hal idx p.1 right
    kernel_exact (apply_raw% (@padded_reverse _ _ _ _ A₀ L R r₀ r₁)
      (B.pairAxisOf edge x h p.1 (T p.1) p.2.val false)
      (B.pairAxisOf edge x h p.1 (T p.1) p.2.val true)
      (B.pairAxisOf_true edge x h p.1 (T p.1) p.2.val))

end Holant.Pauli.Sites.Selection.Plan.Viewed
