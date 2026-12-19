import Holant.TransportProjection

/-! Transport of simultaneous eigenspaces along a walk. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Transport.System
open LinearMap Module
open scoped RealInnerProductSpace Classical

variable {C : Type} {E : C → Type} [∀ a, NormedAddCommGroup (E a)]
    [∀ a, InnerProductSpace ℝ (E a)] [∀ a, FiniteDimensional ℝ (E a)]
    (S : System E) {a b : C}

def Joint (x : E a) := ∀ P, S.Projection P → P x = 0 ∨ P x = x

def Same (x y : E a) := ∀ P, S.Projection P →
  (P x = 0 → P y = 0) ∧ (P x = x → P y = y)

variable {S} {x y : E a} {T : E a →ₗ[ℝ] E b}

theorem through (h : S.route T) {Q : E b →ₗ[ℝ] E b} (g : S.Projection Q)
    (x : E a) : T (adjoint T (Q (T x))) = Q (T x) := by
  have e := LinearMap.congr_fun ((final h).commute g).eq (T x)
  change T (adjoint T (Q (T x))) = Q (T (adjoint T (T x))) at e
  rw [e,S.partial_isometry h]

theorem Joint.fix (hx : S.Joint x) (h : S.route T) (hn : T x ≠ 0) :
    adjoint T (T x) = x := by
  rcases hx _ (initial h) with he|he
  · exact (hn ((S.partial_isometry h x).symm.trans
      ((congrArg T he).trans (map_zero T)))).elim
  exact he

theorem Joint.map (hx : S.Joint x) (h : S.route T) :
    S.Joint (T x) := by
  intro Q g
  rw [← through h g]
  rcases hx _ (pullback h g) with e|e
  · exact Or.inl ((congrArg T e).trans (map_zero T))
  exact Or.inr (congrArg T e)

theorem Same.map (hxy : S.Same x y) (h : S.route T) (hx : S.Joint x)
    (hn : T x ≠ 0) : S.Same (T x) (T y) := by
  intro P g
  obtain ⟨hz,hf⟩ := hxy _ (pullback h g)
  constructor
  · intro e
    have h0 : adjoint T (P (T x)) = 0 := by rw [e,map_zero]
    exact (through h g y).symm.trans ((congrArg T (hz h0)).trans (map_zero T))
  intro e
  have h1 : adjoint T (P (T x)) = x := by rw [e,hx.fix h hn]
  exact (through h g y).symm.trans (congrArg T (hf h1))

theorem Same.reverse {z : E b} (h : S.route T) (hx : S.Joint x)
    (hn : T x ≠ 0) (hz : S.Same (T x) z) : S.Same x (adjoint T z) := by
  have ha : adjoint T (T x) ≠ 0 := by
    intro e
    exact hn ((S.partial_isometry h x).symm.trans (by rw [e,map_zero]))
  simpa only [hx.fix h hn] using hz.map (S.rev h) (hx.map h) ha

theorem Same.final {z : E b} (h : S.route T) (hz : S.Same (T x) z) :
    T (adjoint T z) = z :=
  (hz _ (System.final h)).2 (S.partial_isometry h x)

end Holant.Transport.System
