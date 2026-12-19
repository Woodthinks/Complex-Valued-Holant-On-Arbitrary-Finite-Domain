import Holant.ClassicalRouteToralTravel

/-! A toral slot phase can be pulled through any actual pure path. The
pulled phase belongs to the same starting weight space for every path. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed Holant.Channel.Filtration.Local
open Slot.Toral
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection} {A : W.Diagonal r}
  {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}

omit [DecidableEq D] in
theorem pullback_phase (h : Preserves (weightSpace A x) (weightSpace A y) (routeFrame A M))
    {q : SpaceAt y → ℝ} (hq : q ∈ weightSpace A y) :
    ∃ p ∈ weightSpace A x,
      angleGate (coordinates A x) p * M = M * angleGate (coordinates A y) q := by
  let U := (coordinates A x).val
  let V := (coordinates A y).val
  obtain ⟨p,hp,e⟩ := h.back q hq
  let B := Matrix.diagonal (angleUnit ∘ p)
  let E := Matrix.diagonal (angleUnit ∘ q)
  have hDiag : B * routeFrame A M = routeFrame A M * E := by
    ext i j
    change (Matrix.diagonal (angleUnit ∘ p) * routeFrame A M) i j =
      (routeFrame A M * Matrix.diagonal (angleUnit ∘ q)) i j
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases he : routeFrame A M i j = 0
    · rw [he,mul_zero,zero_mul]
    have ht := e j i he
    change q j = p i at ht
    change angleUnit (p i) * routeFrame A M i j = routeFrame A M i j * angleUnit (q j)
    rw [ht,mul_comm]
  have hRaw : B * (Uᴴ*M*V) = (Uᴴ*M*V) * E := hDiag
  refine ⟨p,hp,?_⟩
  change (U*B*Uᴴ)*M = M*(V*E*Vᴴ)
  have h1 : (U*B*Uᴴ)*M = U * (B * (Uᴴ*M*V)) * Vᴴ := by
    simp only [Matrix.mul_assoc]
    rw [show V * Vᴴ = 1 from rot_right (coordinates A y),Matrix.mul_one]
  have h2 : U * ((Uᴴ*M*V) * E) * Vᴴ = M*(V*E*Vᴴ) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ,rot_right,Matrix.one_mul]
  exact h1.trans ((congrArg (fun T => U*T*Vᴴ) hRaw).trans h2)

theorem Travel.pullback_phase (H : Pauli.Physical S) (w t : ∀ v, Directions (r.localDirections v))
    (hA : W.Dual r A) (g : W.Travel (r.updated w t) x y M)
    {q : SpaceAt y → ℝ} (hq : q ∈ weightSpace A y) :
    ∃ p ∈ weightSpace A x,
      angleGate (coordinates A x) p * M = M * angleGate (coordinates A y) q :=
  Holant.Pauli.Sites.Selection.pullback_phase (g.weights_composed H w t hA) hq

end Holant.Pauli.Sites.Selection
