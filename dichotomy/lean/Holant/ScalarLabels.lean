import Holant.ScalarDirection

/-! The subspace of real functions on a physical label set whose
pullbacks are joint weight functions.  Each column of a given block
has the prescribed value on every incident weight. -/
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

def compatible (u : D → ℝ) (a : W.J → ℝ) : Prop :=
  ∀ j x y, ((N.rotated r.Q p)ᴴ * W.L.V j) x y ≠ 0 → u (r.a p x) = a j

def blockSpace : Submodule ℝ (W.J → ℝ) where
  carrier := {a | ∃ u ∈ r.directions p, r.compatible W u a}
  zero_mem' := ⟨0,Submodule.zero_mem _,fun _ _ _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨u,hu,ha⟩ ⟨v,hv,hb⟩
    exact ⟨u+v,Submodule.add_mem _ hu hv,fun j x y e =>
      congrArg₂ (· + ·) (ha j x y e) (hb j x y e)⟩
  smul_mem' := by
    rintro c a ⟨u,hu,ha⟩
    exact ⟨c • u,Submodule.smul_mem _ c hu,fun j x y e =>
      congrArg (c • ·) (ha j x y e)⟩

omit [DecidableEq D] in
theorem scalar_value (f : W.J → ℂ) (j : W.J) :
    Display.diag W.E f * W.L.V j = f j • W.L.V j := by
  rw [Display.diag,Matrix.sum_mul,sum_eq_single_of_mem j (mem_univ _),
    Matrix.smul_mul,W.included]
  intro i _ hne
  rw [Matrix.smul_mul,← W.included j,← Matrix.mul_assoc,W.panel.sectors.orth _ _ hne,
    Matrix.zero_mul,smul_zero]

theorem block_character (H : Physical S) (L : Display.Character)
    {f : W.J → ℂ} (h0 : ∀ i, f i ≠ 0)
    (hf : (N.position p).Allows S (Display.diag W.E f)) :
    (fun i => L (f i)) ∈ r.blockSpace W := by
  obtain ⟨u,hu,h⟩ := r.character_direction W H L h0 hf
  refine ⟨u,hu,?_⟩
  intro j x y e
  let A := N.rotated r.Q p
  let z (k) : ℂ := u (r.a p k)
  change Channel.expand (N.inclusion p)
    (Channel.expand (r.Q p).val (Matrix.diagonal z)) = _ at h
  rw [expand_comp] at h
  change Channel.expand A _ = _ at h
  have b := congrArg (fun B => Aᴴ * B * W.L.V j) h
  have hi : Aᴴ * A = 1 := N.rotated_iso r.Q p
  rw [Channel.expand,← Matrix.mul_assoc,← Matrix.mul_assoc,hi,one_mul,
    Matrix.mul_assoc,Matrix.mul_assoc Aᴴ,scalar_value,Matrix.mul_smul] at b
  have a := congrArg (fun M => M x y) b
  simp only [Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul] at a
  exact Complex.ofReal_injective (mul_right_cancel₀ e a)

end Holant.Pauli.Sites.Toral
