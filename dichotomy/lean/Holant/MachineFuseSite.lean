import Holant.MachineFuseSmall

/-!
# Product eigenline tests at a selected physical site

The only registrations that must be supplied by propagation are
those lying on pure pairs deliberately retained at this site.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Holant.Pauli
open Matrix Channel Cook.Directed Physical
open scoped Kronecker Classical

namespace Change.Ready
variable {I : Type} [Fintype I] [DecidableEq I] {B : I → Type}
  [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
  {f : Config B → ℂ} (h : Ready f)

def unpaired : Finset I := Finset.univ.filter h.Free

theorem survives : h.Retained h.unpaired where
  free i hi := by simp [unpaired,hi]
  pairs p := by
    have a : ¬h.Free p.val.1 := fun e => e _ p.property.1
    have b : ¬h.Free p.val.2 := fun e => e _ p.property.1.flip
    simp [unpaired,a,b]

end Change.Ready

namespace Sites.Selection
open Conditional Slot Slot.Hilbert Change Assembly Oracle.Chart.Weyl
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  [∀ p, DecidableEq (B p)]
  {N : Sites S I B} (W : N.Selection) (H : Physical S) (v : V) (a : W.LabelsAt v)
  {f : ∀ v, Config (Local I B v) → ℂ} (avail : Available (N.P v) S (f v))
  {c : ℂ} {hr : Ready (c • W.ketAt f v a)} {s : Finset (W.Positions v)}
  (r : hr.Retained s)

include avail in
theorem tested (extra : ∀ j : s, ¬hr.Free j.val →
      (W.history H v a).Registered (arena (N.P v)) (Slot.chart (W.localChart v a) j.val))
    (Q : hr.Family) {z : Config (W.Row v a)} (hz : (c • W.ketAt f v a) z ≠ 0) :
    ∃ (n : s → ℕ) (_ : ∀ j, AddCommGroup (Fin (n j)))
      (T : ∀ j : s, Projective (W.Row v a j.val) (Fin (n j))),
      (∀ i, n i = Fintype.card (W.Row v a i.val) ^ 2) ∧
      (∀ i : s, (W.history H v a).Has ((matrices (arena (N.P v))).pair (matrices (arena (N.P v))))
        (expand (lift (Slot.chart (W.localChart v a) i.val) ⊗ₖ lift (Slot.chart (W.localChart v a) i.val))
          (Register.control (T i).lineProjector (T i).lineProjector))) ∧
      ProductTest (D := fun i : s => W.Row v a i.val) (fun i => (T i).lineProjector)
        (r.registered Q z) (r.mass Q • star (r.registered Q z)) := by
  have g (j : s) :
      (W.history H v a).Registered (arena (N.P v)) (Slot.chart (W.localChart v a) j.val) := by
    by_cases h : hr.Free j.val
    · exact W.all_free H v a avail hr j.val h
    exact extra j h
  unfold History.Registered at g
  choose n group T size control using g
  let _ := group
  refine ⟨n,group,T,size,control,?_⟩
  have hv : (W.localChart v a)ᴴ * W.localChart v a = 1 := (Slot.Array.grid (W.grids v)).iso a
  exact History.product_test T H hv (W.ketAt_available H v a avail c) control r Q hz

end Sites.Selection
end Holant.Pauli
