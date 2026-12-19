import Holant.ClassicalSignal
import Holant.ClassicalMirror
import Holant.PlacementTurn

/-! The local route controls use the incoming edge labels in their
actual orientations. A tuple read can reuse one global coordinate at
both ends of a loop without adding a second global choice. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section

namespace Holant.Pauli.Display

open Matrix Channel Cook.Directed Conditional ClassicalSum
open scoped Classical Kronecker

variable {C D A B X I J : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Bundle C} {S : Set (Gate G D)}
  [Fintype I] [Fintype A] [DecidableEq A] {P : Placement C D A} {E : I → Op A}

omit [DecidableEq D] [Nonempty D] [Fintype A] [DecidableEq A] in
theorem Reads.mirror {Q : Placement C D B} {R : Placement C D X}
    {e : B ≃ X} (order : Placement.Order Q.dual R e) {F : J → Op B} {x : I → J}
    (h : Reads S P E Q F x) : Reads S P E R (fun j => Conditional.mirror e (F j)) x := by
  have turn := ((same P).parallel order.inverse).move (Placement.Allows.reverse h)
  have eq : (Register.reverseLast (Register.control E (fun i => F (x i)))).submatrix
      ((Equiv.refl A).prodCongr e.symm) ((Equiv.refl A).prodCongr e.symm) =
      Register.control E (fun i => Conditional.mirror e (F (x i))) := by
    ext ⟨a,b⟩ ⟨a',b'⟩
    simp only [Register.reverseLast, Register.control, Conditional.mirror, Matrix.submatrix_apply,
      Matrix.of_apply, Matrix.sum_apply, Matrix.kronecker_apply, Matrix.transpose_apply,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
  change (P.pair R).Allows S (Register.control E (fun i => Conditional.mirror e (F (x i))))
  rw [← eq]
  exact turn

attribute [local instance] tupleSort Family.tupleEq

theorem Reads.tuple (H : Physical S) (h : Code S P E)
    {σ : Type} {L : σ → Type} [∀ u,Fintype (L u)] (W : Catalog S L)
    [Fintype J] [DecidableEq J] (s : J → σ) (x : I → Tuple L s)
    (hx : ∀ j, Reads S P E (W.P (s j)) (W.E (s j)) (fun i => x i j)) :
    Reads S P E (W.place s) (W.sectors s) x := by
  have line (j : J) := link H (W.code (s j)) (fun i => x i j) (fun y : Tuple L s => y j)
    (hx j) (W.watch H s j)
  have graph := all H h (W.joint H s) (fun j i y => x i j = y j) line
  have eq (i : I) (y : Tuple L s) : (∀ j, x i j = y j) ↔ x i = y := funext_iff.symm
  have copy (i : I) : diag (W.sectors s)
      (fun y => if ∀ j, x i j = y j then (1 : ℂ) else 0) = W.sectors s (x i) := by
    simp only [diag, eq]
    rw [Finset.sum_eq_single_of_mem (x i) (Finset.mem_univ _)]
    · rw [ite_eq_left rfl, one_smul]
    intro y _ hy
    rw [ite_eq_right (Ne.symm hy), zero_smul]
  rw [as_control] at graph
  simpa only [Reads, copy] using graph

namespace Catalog

theorem watch_as (H : Physical S) {σ : Type} {L : σ → Type} [∀ u,Fintype (L u)]
    (W : Catalog S L) [DecidableEq I] (s : I → σ) (i : I) (t : σ) (h : s i = t) :
    Reads S (W.place s) (W.sectors s) (W.P t) (W.E t)
      (fun x => cast (congrArg L h) (x i)) := by
  subst t
  exact W.watch H s i

theorem watch_tuple (H : Physical S) {σ : Type} {L : σ → Type} [∀ u,Fintype (L u)]
    (W : Catalog S L) [DecidableEq I] [Fintype J] [DecidableEq J] (s : I → σ) (u : J → I) :
    Reads S (W.place s) (W.sectors s) (W.place (s ∘ u)) (W.sectors (s ∘ u))
      (fun x j => x (u j)) :=
  Reads.tuple H (W.joint H s) W (s ∘ u) _ (fun j => W.watch H s (u j))

end Catalog

end Holant.Pauli.Display
