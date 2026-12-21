import Framework.QuotientGluing

/-! Equivalence of the indexed observable systems. Preserving ordered diagrams fixes all labels, permutations and cups. Gluing along the empty set is juxtaposition. All boundary maps are forced. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Holant.Framework.Observed.Model


variable {k : ℕ} {r : Fin k → ℕ} {D L : Type}
variable [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L]
variable (M : Model r D) (N : Model r L)

structure Isomorphism where
  map (A : Type) [Fintype A] [DecidableEq A] : M.Q A ≃ₗ[ℂ] N.Q A
  generators {A : Type} [Fintype A] [DecidableEq A] (G : Pattern r A) :
    map A (M.state G)=N.state G
  natural {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (e : A ≃ B) (x : M.Q A) : map B (M.permute e x)=N.permute e (map A x)
  gluing {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (x : M.Q (A ⊕ B)) (y : M.Q (A ⊕ C)) :
    map _ (M.glue x y)=N.glue (map _ x) (map _ y)

def comparison (h : M.Agrees N) : M.Isomorphism N where
  map A := M.exchange N h A
  generators := M.exchange_state N h
  natural := M.exchange_permute N h
  gluing := M.exchange_glue N h

theorem canonical (e : M.Isomorphism N) (h : M.Agrees N) : e=M.comparison N h := by
  have t : e.map=(M.comparison N h).map := by
    funext A _ _
    exact M.unique N h (e.map A) e.generators
  cases e
  exact congrArg (fun e => e) (by congr)

theorem equivalence : M.Agrees N ↔ ∃! _ : M.Isomorphism N, True := by
  constructor
  · exact fun h => ⟨comparison M N h,trivial,fun e _ => canonical M N e h⟩
  rintro ⟨e,_,_⟩
  exact M.enough N (e.map Empty) e.generators

end Holant.Framework.Observed.Model
