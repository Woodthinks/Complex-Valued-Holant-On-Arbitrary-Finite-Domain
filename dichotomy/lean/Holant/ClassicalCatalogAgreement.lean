import Holant.ClassicalCatalogRelabel
import Holant.ClassicalProbes

/-! A physical binary relation on two sorts is also a test on any
pair of coordinates of the full catalogue. In particular the tag read
from a line letter can be compared to the block at its endpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

namespace Holant.Pauli.Display
open Matrix Channel Cook.Directed ClassicalSum
open scoped Classical Kronecker
attribute [local instance] tupleSort Family.tupleEq Catalog.occupiedTuple

variable {C D σ I : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)} {L : σ → Type} [∀ s,Fintype (L s)]

theorem Reads.rename {X Y A B K : Type} [Fintype A] [Fintype B]
    {P : Placement C D X} {Q : Placement C D Y}
    {E : A → Op X} {F : K → Op Y} {tag : A → K}
    (h : Reads S P E Q F tag) (e : B ≃ A) :
    Reads S P (E ∘ e) Q F (tag ∘ e) := by
  have same : Register.control (E ∘ e) (fun i => F ((tag ∘ e) i)) =
      Register.control E (fun i => F (tag i)) := e.sum_comp (fun i => E i ⊗ₖ F (tag i))
  rw [Reads,same]
  exact h

namespace Catalog

variable [DecidableEq D] [Nonempty D] (W : Catalog S L) (H : Physical S)
  (s : I → σ) (i j : I)

include H in
theorem binary_at (f : L (s i) → L (s j) → ℂ)
    (gate : ((W.P (s i)).pair (W.P (s j))).Allows S
      (Reader.controlled (W.E (s i)) (W.E (s j)) f)) :
    W.Has s (fun x => f (x i) (x j)) := by
  intro fi di
  have left : Reads S (W.place s) (W.sectors s) (W.P (s i)) (W.E (s i)) (fun x => x i) :=
    W.watch H s i
  have right : Reads S (W.place s) (W.sectors s) (W.P (s j)) (W.E (s j)) (fun x => x j) :=
    W.watch H s j
  have paired := Reads.pair H (W.joint H s) left right
  have display : ((W.P (s i)).pair (W.P (s j))).Allows S
      (diag (prod (W.E (s i)) (W.E (s j))) (fun p => f p.1 p.2)) := by
    rw [prod_diag (W.E (s i)) (W.E (s j)) f]
    exact gate
  exact Reads.pull (f := fun p => f p.1 p.2) H (W.joint H s)
    ((W.code (s i)).pair (W.code (s j))) paired display

include H in
theorem agreement_at [DecidableEq (L (s j))] (tag : L (s i) → L (s j))
    (read : Reads S (W.P (s i)) (W.E (s i)) (W.P (s j)) (W.E (s j)) tag) :
    W.Has s (fun x => if tag (x i) = x j then 1 else 0) :=
  W.binary_at H s i j (fun u v => if tag u = v then 1 else 0)
    (Display.link H (W.code (s j)) tag id read (W.code (s j)).copy)

variable {O K : Type} [CommRing O] [Field K] (φ : O →+* ℂ) (ρ : O →+* K)

theorem realizes_agreement_at [DecidableEq (L (s j))] (tag : L (s i) → L (s j))
    (read : Reads S (W.P (s i)) (W.E (s i)) (W.P (s j)) (W.E (s j)) tag)
    (A : Set (Tuple L s)) (test : ∀ x,x ∈ A ↔ tag (x i) = x j) :
    ((W.family H).integral φ).Realizes ρ s A := by
  let f (x : Tuple L s) : O := if tag (x i) = x j then 1 else 0
  refine ⟨f,?_,fun x => ?_⟩
  · change (W.family H).has s (φ ∘ f)
    have same : φ ∘ f = fun x => if tag (x i) = x j then 1 else 0 := by
      funext x
      simp [f,apply_ite]
    rw [same]
    exact W.displayed H (W.agreement_at H s i j tag read)
  · simp [f,test x,apply_ite]

end Catalog
end Holant.Pauli.Display
