import Holant.MachineTransitionActual

/-!
# The candidate support identity

The trial list can be built before any input blocks are chosen.
After choosing them, a candidate passes automatically as soon as
one visit is a product. At each all-pure candidate the same transfer
test evaluates the trace of its actual coefficient product.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Transfer.Actual
open Tour ClassicalSum.Cycle

variable {X I K : Type} {n b d : ℕ} [Field K] [DecidableEq K]
variable {D : Local X I n b d K} {G : Guide n b} {x : X} {P : Pairing n}
variable {M : End n → Matrix (Fin d) (Fin d) K}
variable (A : Actual D G x P M)
include A

theorem local_trace {p : Tour.Path n} (f : G.Permits p) :
    (D.data p).schedule.run.test.accepts x ↔
      ((∀ i, A.pureAt p i) → (List.ofFn (A.coefficients p)).prod.trace ≠ 0) :=
  (D.data p).trace x (D.available p A.seen)
    (A.label ∘ p.position) (A.sector ∘ p.position) (A.coefficients p)
    (fun i => A.transfer (p.position i) (p.position (finRotate _ i))) (A.pureAt p)
    (A.initial _) (fun i => A.option _ _ (f i)) (fun i => A.step _ _ (f i))

theorem correct {p : Tour.Path n} (q : p.Proper) (f : G.Permits p) :
    (D.data p).schedule.run.test.accepts x ↔ (p.Follows P → Guide.trace M p ≠ 0) := by
  refine (A.local_trace f).trans ?_
  by_cases a : A.activeAt (p.position 0)
  · constructor
    · intro h g
      obtain ⟨u,v⟩ := A.registered_test a g
      have t := h u
      rw [v] at t
      exact t
    · intro h u
      have g := A.follows a u
      rw [(A.registered_test a g).2]
      exact h g
  · exact iff_of_true (A.registered p q f a) (A.inactive_trace a q)

theorem support :
    (∀ z ∈ P.walks M, z.value ≠ 0) ↔ ∀ i, ((D.batch G).trial i).accepts x := by
  refine G.all_pass P M A.representative A.predictable
    (fun p => (D.data p).schedule.run.test) x ?_ (fun _ => A.correct)
  intro j
  by_cases a : A.activeAt ((P.track j).position 0)
  · exact Or.inl (A.eligible a (P.track_follows j))
  · exact Or.inr (A.inactive_trace a (P.track_proper j) (P.track_follows j))

end Holant.Oracle.Transfer.Actual
