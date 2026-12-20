import Holant.ClassicalUniformPrefixSurjective
import Holant.ClassicalHistoryChange
import Holant.ClassicalUniformPrefixRegisteredCenter

/-! The supported arbitrary-prefix first change produces the actual
complete physical center in the original history. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change.PrefixWindow
open Matrix Channel Cook.Directed History Slot.Hilbert
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {I C D X Y Z E F G : Type} [Fintype I] [DecidableEq I]
  {B : I → Type} [∀ i,Fintype (B i)] [∀ i,Nonempty (B i)]
  [∀ i,DecidableEq (B i)] {f : Config B → ℂ} {ready : Ready f} {j : I}
  (W : Change.PrefixWindow ready j) (K : Change.PrefixSupport ready W.s)
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Fintype E] [DecidableEq E] [Nonempty E]
  [Fintype F] [DecidableEq F] [Nonempty F]
  [Fintype G] [DecidableEq G] [Nonempty G]
  {base : Cook.Directed.Bundle C} {S : Set (Gate base D)} (H : Physical S) (h : History S)
  (P : Placement C D X) (Q : Placement C D Y) (R : Placement C D Z)
  (U : Matrix X (B j × E) ℂ) (V : Matrix Y (Fin K.dim × F) ℂ)
  (W' : Matrix Z (B W.i × G) ℂ)

include H in
theorem middle_change_registered (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (hw : W'ᴴ * W' = 1)
    (nontrivial : 1 < ready.ranks.dim j)
    (independent : ready.ranks.independent j W.s)
    (pair : ready.ranks.independent j {W.i})
    (dependent : ready.ranks.dependent j (insert W.i W.s))
    (gate : h.Has ((P.pair Q).pair R) (present (joint U V) W' (W.middleDensity K))) :
    h.Registered P U := by
  let _ : Nonempty (Fin K.dim) := ⟨⟨0,K.positiveDim⟩⟩
  exact History.at_change H hu hv hw gate (W.middleDensity_positive K)
    (ready.full j) K.density_positive (W.prefix_density_trace K)
    (W.middle_left_independent K nontrivial independent)
    (W.middle_neighbour_product K nontrivial pair)
    (W.middle_change_surjective K nontrivial dependent)

include H in
theorem middle_change_center (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (hw : W'ᴴ * W' = 1)
    (nontrivial : 1 < ready.ranks.dim j)
    (independent : ready.ranks.independent j W.s)
    (pair : ready.ranks.independent j {W.i})
    (dependent : ready.ranks.dependent j (insert W.i W.s))
    (gate : h.Has ((P.pair Q).pair R) (present (joint U V) W' (W.middleDensity K))) :
    ∃ (n : ℕ) (_ : AddCommGroup (Fin n)) (T : Projective (B j) (Fin n)),
      n = Fintype.card (B j) ^ 2 ∧
      h.Has (Physical.matrices (Physical.matrices P)) (∑ i,outer (packetLine U T i)) := by
  exact History.registered_center h P U
    (W.middle_change_registered K H h P Q R U V W' hu hv hw nontrivial independent pair dependent gate)

end Holant.Pauli.Change.PrefixWindow
