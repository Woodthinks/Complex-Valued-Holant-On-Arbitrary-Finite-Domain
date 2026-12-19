import Holant.MachineFuseSpots

/-!
# Product tests in the least propagated bases

The basis at a retained position is fixed at the incidence profile.
It is therefore the same for every nonzero compatible local tuple.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Conditional Slot Change Assembly Oracle.Chart.Weyl
open scoped Kronecker Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {W : N.Selection}
  (F : W.Registering) {f : ∀ v, Config (Local I B v) → ℂ}
  [∀ p, DecidableEq (B p)] [DecidableEq D] [Nonempty D] (H : Physical S)
  (avail : ∀ v, Available (N.P v) S (f v)) (v : V) (a : W.LabelsAt v)

abbrev siteBasis (i : W.retainedAt f v a) :=
  here F v a ⟨i.val,W.contains f H avail v a i.property⟩

theorem least_test {c : ℂ} {hr : Ready (c • W.ketAt f v a)}
    (Q : hr.Family) {z : Config (W.Row v a)}
    (hz : (c • W.ketAt f v a) z ≠ 0) :
    let r := W.compatibleSet f v a hr
    ProductTest (D := fun i : W.retainedAt f v a => W.Row v a i.val)
      (fun i => (siteBasis F H avail v a i).T.lineProjector)
      (r.registered Q z) (r.mass Q • star (r.registered Q z)) := by
  let _ : ∀ i : W.retainedAt f v a, AddCommGroup (Fin (siteBasis F H avail v a i).n) :=
    fun i => (siteBasis F H avail v a i).group
  exact History.joint_test (I := W.Positions v) (B := W.Row v a) (V := W.localChart v a)
    (f := c • W.ketAt f v a) (h := W.history H v a) (P := arena (N.P v))
    (e := hr) (z := z) H (G := fun i : W.retainedAt f v a => Fin (siteBasis F H avail v a i).n)
    (s := W.retainedAt f v a) (fun i => (siteBasis F H avail v a i).T) ((Slot.Array.grid (W.grids v)).iso a)
    (W.ketAt_available H v a (avail v) c)
    (fun i => project F v a H ⟨i.val,W.contains f H avail v a i.property⟩)
    (W.compatibleSet f v a hr) Q hz

end Holant.Pauli.Sites.Selection
