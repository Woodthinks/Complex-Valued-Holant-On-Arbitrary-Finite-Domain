import Holant.ScalarCoverRouteDimensions
import Holant.ScalarCoverRouteMatrixHEq
import Holant.ScalarCoverRouteEnds
import Holant.ScalarCoverRelays

/-! In either orientation the numbered pure pair is the physical
matrix on the pair of axes, up to its chosen scalar. -/
set_option autoImplicit false
set_option maxHeartbeats 160000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local Oracle.Tour
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus
open scoped Classical

private theorem scaled_submatrix {I J X Y : Type} (M N : Matrix X Y ℂ) (u : I → X) (v : J → Y)
    (P : Matrix I J ℂ) (c : ℂ) (coef : M = c • N) (view : P = N.submatrix u v) :
    M.submatrix u v = c • P := by
  subst M
  subst P
  rfl

private theorem oriented_pair_entry {α : Type} {n : ℕ}
    (e : α × Bool ≃ Oracle.Tour.End n) (D : Fin n → Type)
    (U : ∀ p : α, Matrix (D (e (p,false)).1) (D (e (p,true)).1) ℂ)
    (p : α) (X : Bool → Type) (A : ∀ b : Bool, Matrix (X b) (X (!b)) ℂ)
    (c : ℂ) (indices : ∀ b, D (e (p,b)).1 = X b)
    (forward : HEq (U p) (c • A false)) (reverse : A true = (A false)ᵀ) (b : Bool) :
    HEq (Pairing.pairEntries (D:=D) e U (e (p,b))) (c • A b) := by
  cases b
  · exact (Pairing.pairEntries_forward_heq (D:=D) e U p).trans forward
  · have trans {J K L R : Type} (M : Matrix J K ℂ) (N : Matrix L R ℂ)
        (h₀ : J = L) (h₁ : K = R) (same : HEq M N) : HEq Mᵀ Nᵀ := by
      subst L
      subst R
      rw [eq_of_heq same]
    have flip := trans (U p) (c • A false) (indices false) (indices true) forward
    have rev : (c • A false)ᵀ = c • A true := by rw [reverse,Matrix.transpose_smul]
    exact (Pairing.pairEntries_backward_heq (D:=D) e U p).trans (flip.trans rev.heq)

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
  (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)
  {n : ℕ} (idx : B.PureWire edge x ≃ Fin n)

omit [Fintype Ω] [DecidableEq Ω] in
theorem oriented_pair_axis
    (M : ∀ p : CoverPair x T, PairTable x T p) (p : CoverPair x T) (b : Bool)
    (c : ℂ) (hc : M p = c • Book.pureRow (x p.1.1 p.1.2) (T p.1) p.2) :
    let e := B.routeEnds edge x h hal T idx
    HEq (Pairing.pairEntries (D:=B.routeCarrier edge x idx) e
      (B.routeTable edge x h hal T idx M) (e (p,b)))
      (c • B.pairAxis edge x h p.1 (T p.1) p.2 b) := by
  let e := B.routeEnds edge x h hal T idx
  let X (side : Bool) := B.axisCarrier x (B.atPair edge x p.1 (T p.1) p.2 side).1
  have indices (side : Bool) : B.routeCarrier edge x idx (e (p,side)).1 = X side :=
    congrArg (fun q : AxEnd (W:=W) (pin:=pin) (Ω:=Ω) => B.axisCarrier x q.1)
      (B.routePhysicalEnd_read edge x h hal T idx p side)
  let r₀ := (B.axisRead edge x h p.1 p.2.val.val.1).symm
  let r₁ := (B.axisRead edge x h p.1 p.2.val.val.2).symm
  have first := scaled_submatrix (M p) (Book.pureRow (x p.1.1 p.1.2) (T p.1) p.2) r₀ r₁
    (B.pairAxis edge x h p.1 (T p.1) p.2 false) c hc (B.pairAxis_false edge x h p.1 (T p.1) p.2)
  have forward := (B.routeTable_heq_from_reads edge x h hal T idx M p).trans first.heq
  exact oriented_pair_entry e (B.routeCarrier edge x idx) (B.routeTable edge x h hal T idx M)
    p X (B.pairAxis edge x h p.1 (T p.1) p.2) c indices forward
    (B.pairAxis_true edge x h p.1 (T p.1) p.2) b

end Holant.Pauli.Sites.Selection.Plan.Viewed
