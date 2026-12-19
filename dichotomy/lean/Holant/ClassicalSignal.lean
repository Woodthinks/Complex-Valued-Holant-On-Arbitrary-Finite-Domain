import Holant.ClassicalCatalog
import Holant.ClassicalProbes

/-!
# Boolean relations on arbitrary tuple coordinates

A displayed test can consult any finite collection of observed
registers. Its nonzero predicate lifts to an integral indicator over
every coefficient ring and hence survives in every residue field.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Display

open Conditional Change Assembly

variable {C D σ I J K Z : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  {L : σ → Type} [∀ u, Fintype (L u)]

namespace Catalog

attribute [local instance] tupleSort Family.tupleEq occupiedTuple

variable (W : Catalog S L) (H : Physical S) [fi : Fintype I] [di : DecidableEq I]
  [Fintype J] [Fintype K] [Fintype Z] {s : I → σ} {f : Tuple L s → ℂ}

theorem shown (H : Physical S) (hg : (W.place s).Allows S (diag (W.sectors s) f)) : (W.family H).has s f := by
  apply W.displayed H
  intro fj dj
  obtain rfl : fi = fj := Subsingleton.elim _ _
  obtain rfl : di = dj := Subsingleton.elim _ _
  exact hg

variable {A B X : Type} [Fintype A] [Fintype B] [Fintype X]
  [DecidableEq A] [DecidableEq B] [DecidableEq X]
  {Q : Placement C D A} {R : Placement C D B} {T : Placement C D X}
  {F : J → Op A} {U : K → Op B} {V : Z → Op X}
  {x : Tuple L s → J} {y : Tuple L s → K} {z : Tuple L s → Z}

theorem signal (H : Physical S) (h : Code S Q F)
    (hx : Reads S (W.place s) (W.sectors s) Q F x)
    {w : J → ℂ} (hg : Q.Allows S (diag F w)) :
    (W.family H).has s (fun a => w (x a)) :=
  W.shown H (hx.pull H (W.joint H s) h hg)

theorem binary (H : Physical S) (h : Code S Q F) (k : Code S R U)
    (hx : Reads S (W.place s) (W.sectors s) Q F x)
    (hy : Reads S (W.place s) (W.sectors s) R U y)
    {w : J → K → ℂ} (hg : (Q.pair R).Allows S (Reader.controlled F U w)) :
    (W.family H).has s (fun a => w (x a) (y a)) := by
  rw [← prod_diag] at hg
  exact W.signal (w := fun t : J × K => w t.1 t.2) (x := fun a => (x a,y a)) H (h.pair k) (hx.pair H (W.joint H s) hy) hg

theorem ternary (H : Physical S) (h : Code S Q F) (k : Code S R U) (l : Code S T V)
    (hx : Reads S (W.place s) (W.sectors s) Q F x)
    (hy : Reads S (W.place s) (W.sectors s) R U y)
    (hz : Reads S (W.place s) (W.sectors s) T V z)
    {w : J × K → Z → ℂ} (hg : ((Q.pair R).pair T).Allows S
      (Reader.controlled (prod F U) V w)) :
    (W.family H).has s (fun a => w (x a,y a) (z a)) :=
  W.binary (w := w) (x := fun a => (x a, y a)) H (h.pair k) l (hx.pair H (W.joint H s) hy) hz hg

variable {O K' : Type} [CommRing O] [Field K'] (φ : O →+* ℂ) (ρ : O →+* K')

omit [DecidableEq I] in
theorem support (H : Physical S) (hf : (W.family H).has s f)
    {p : Tuple L s → Prop} (hp : ∀ a, p a ↔ f a ≠ 0) :
    ((W.family H).integral φ).Realizes ρ s {a | p a} := by
  refine ⟨fun a => if f a ≠ 0 then 1 else 0,?_,fun a => ?_⟩
  · change (W.family H).has s (fun a => φ (if f a ≠ 0 then 1 else 0))
    simpa only [apply_ite φ,map_one,map_zero] using (W.family H).indicator hf
  simp [hp]

end Catalog

end Display

end Holant.Pauli

