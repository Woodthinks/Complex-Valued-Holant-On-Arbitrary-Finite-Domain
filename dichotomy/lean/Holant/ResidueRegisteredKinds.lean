import Holant.ResidueTerminalPrimal
import Holant.ScalarBookedData
import Holant.ScalarCoverRegisteredBookRead

/-! A change of retained letters fixes the physical refinement label. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed

open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input kind)
open Holant.Pauli.Torus
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed)

theorem word_kind_of_marks (H : Pauli.Physical S) (v : V) (a : W.LabelsAt v)
    (x y : Config (W.Row v a)) (same : ∀ i, Mark A v a i (x i) = Mark A v a i (y i)) :
    kind pin (r.refined pin) v (B.word v a x) = kind pin (r.refined pin) v (B.word v a y) := by
  funext i
  let q : Σ v,I v := ⟨v,i⟩
  let c := (pin q).1
  let move := B.rename q
  let x₀ := group (W.grids v) a x i
  let y₀ := group (W.grids v) a y i
  let j := move.block (a i)
  change r.refined pin c (P.loc c ⟨j,move.words (a i) x₀⟩) =
    r.refined pin c (P.loc c ⟨j,move.words (a i) y₀⟩)
  rw [P.labels,P.labels,r.names.names (headAt pin c)]
  intro z hz
  apply (A (headAt pin c)).total j H _ hz
  intro t
  obtain ⟨t,rfl⟩ := move.axis.surjective t
  have read (w : Config ((W.item q).L.T (a i))) :
      (A (headAt pin c)).mark j (move.axis t) (move.words (a i) w (move.axis t)) =
        (A q).mark (a i) t (w t) := by
    exact (congrArg ((A (headAt pin c)).mark j (move.axis t))
      (move.reads (a i) w t)).trans (move.labels (a i) t (w t))
  exact (read x₀).trans ((same ⟨i,t⟩).trans (read y₀).symm)

theorem word_kind_of_retained (H : Pauli.Physical S) {f : Input ℂ D I}
    (avail : ∀ v,Assembly.Available (N.P v) S (f v)) (v : V) (a : W.LabelsAt v)
    (x y : Config (W.Row v a)) (same : ∀ i, i ∉ W.retainedAt f v a → x i = y i) :
    kind pin (r.refined pin) v (B.word v a x) = kind pin (r.refined pin) v (B.word v a y) := by
  apply B.word_kind_of_marks H v a x y
  intro i
  by_cases keep : i ∈ W.retainedAt f v a
  · exact retained_constant H avail A v a i keep (x i) (y i)
  · exact congrArg (Mark A v a i) (same i keep)

end Holant.Pauli.Sites.Selection.Plan.Viewed
