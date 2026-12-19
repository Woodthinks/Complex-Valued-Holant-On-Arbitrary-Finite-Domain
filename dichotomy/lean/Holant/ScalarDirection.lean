import Holant.ScalarCommute
import Holant.ScalarCharacter

/-! Local character extraction from the classical projections.  The
change is a true direction in the very same torus that was used to
label the occupied support. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Pauli.Sites.Toral
open Matrix Finset Channel Conditional Gauge Corners Mixing Interpolation Change Assembly
open Cook.Directed
open scoped MatrixOrder ComplexOrder Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} (r : N.Toral)
  {p : Σ v, I v} (W : N.Profile p) [DecidableEq D]

theorem character_direction (H : Physical S) (L : Display.Character)
    {f : W.J → ℂ} (h0 : ∀ i, f i ≠ 0)
    (hf : (N.position p).Allows S (Display.diag W.E f)) :
    ∃ u ∈ r.directions p, Channel.expand (N.inclusion p)
      (realRotate (r.Q p) (u ∘ r.a p)) =
        Display.diag W.E (fun j => (L (f j) : ℂ)) := by
  let A := N.inclusion p
  have hu : Aᴴ * A = 1 := (N.oriented p).iso
  have hs : ∑ j, W.E j = A * Aᴴ := W.panel.total
  let R := N.returnSet p
  have h1 : 1 ∈ R := returns.one (N.oriented p).gate
  have hm : ∀ X ∈ R, ∀ Y ∈ R, X * Y ∈ R :=
    fun _ hx _ hy => returns.mul (N.oriented p).iso hx hy
  have hF : Channel.expand Aᴴ (Display.diag W.E f) ∈ R := by
    change (N.position p).Allows S (Channel.expand A (Channel.expand Aᴴ _))
    rw [Display.on_range W.panel.sectors hs]
    exact hf
  let g := fun i => (L (f i) : ℂ)
  let T := Channel.expand Aᴴ (Display.diag W.E g)
  have hT : T ∈ Mixing.tangent R := L.tangent W.panel.sectors hu hs h1 hm h0 hF
  have hH : T.IsHermitian := by
    change (Channel.expand Aᴴ (Display.diag W.E g))ᴴ = _
    rw [expand_star,Display.diag_adj W.panel.sectors]
    simp [T,g]
  have hc (z : N.Kept p → ℝ) (hz : z ∈ toral R (r.Q p)) :
      Commute T (realRotate (r.Q p) z) := by
    unfold Commute SemiconjBy T
    rw [Display.diag,expand_sum,Matrix.sum_mul,Matrix.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [expand_scalar,Matrix.smul_mul,Matrix.mul_smul,(r.scalar_commute W H j hz).eq]
  have hread := r.frames.1 p.1 p.2
  obtain ⟨z,hz,he⟩ := hread.expand ((Holant.Pauli.Torus.System.localChoice r.T p.1).maximal
    p.2 hT hH (by
      intro B hB
      obtain ⟨y,hy,rfl⟩ := hread.expand hB
      exact hc y hy))
  obtain ⟨u,hu',e⟩ := (r.names.names p).factor hz
  refine ⟨u,hu'.1,?_⟩
  have ez : u ∘ r.a p = z := (funext e).symm
  rw [ez,he]
  exact Display.on_range W.panel.sectors hs g

end Holant.Pauli.Sites.Toral
