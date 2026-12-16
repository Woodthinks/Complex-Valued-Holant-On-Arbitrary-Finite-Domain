import Holant.ChannelExpectation
import Holant.Criterion

/-!
# The four-port powers of a channel

The ordered entries are Sⁿ(E_dc)ᵃᵇ. Matrix flattening takes columns in the
order dc. The conjugation relation swaps the two pairs of positions, as
required by the ordinary directed test on a single physical wire.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]

open Filter Topology

variable [DecidableEq X]

def pack : Op X ≃ₗ[ℂ] (X × X → ℂ) where
  toFun A p := A p.1 p.2
  invFun u := Matrix.of fun i j => u (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def matrixAt (e : Op X ≃ₗ[ℂ] (X × X → ℂ)) (P : Op X →ₗ[ℂ] Op X) : Op (X × X) :=
  LinearMap.toMatrix' ((e.toLinearMap.comp P).comp e.symm.toLinearMap)

theorem matrixAt_apply (e : Op X ≃ₗ[ℂ] (X × X → ℂ)) (P : Op X →ₗ[ℂ] Op X) (A : Op X) :
    matrixAt e P *ᵥ e A = e (P A) := by
  rw [matrixAt, LinearMap.toMatrix'_mulVec]
  simp

theorem matrixAt_rank_le (e f : Op X ≃ₗ[ℂ] (X × X → ℂ)) (P : Op X →ₗ[ℂ] Op X) :
    (matrixAt e P).rank ≤ (matrixAt f P).rank := by
  let C := LinearMap.toMatrix' (e.toLinearMap.comp f.symm.toLinearMap)
  let B := LinearMap.toMatrix' (f.toLinearMap.comp e.symm.toLinearMap)
  have he : matrixAt e P = C * matrixAt f P * B := by
    apply Matrix.ext_of_mulVec_single
    intro i
    obtain ⟨A, ha⟩ := e.surjective (Pi.single i (1 : ℂ))
    have hb : B *ᵥ e A = f A := by simp [B]
    have hc : C *ᵥ f (P A) = e (P A) := by simp [C]
    rw [← ha, matrixAt_apply, ← Matrix.mulVec_mulVec, hb, ← Matrix.mulVec_mulVec,
      matrixAt_apply, hc]
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem matrixAt_rank (e f : Op X ≃ₗ[ℂ] (X × X → ℂ)) (P : Op X →ₗ[ℂ] Op X) :
    (matrixAt e P).rank = (matrixAt f P).rank :=
  le_antisymm (matrixAt_rank_le e f P) (matrixAt_rank_le f e P)

def bend (P : Op X →ₗ[ℂ] Op X) : Four X :=
  fun p => P (Matrix.single (p (true,true)) (p (true,false)) 1) (p (false,false)) (p (false,true))

def diagramMatrix (T : Four X) : Op (X × X) :=
  Matrix.of fun r s => T (Cover.args r.1 r.2 s.2 s.1)

theorem diagramMatrix_bend (P : Op X →ₗ[ℂ] Op X) : diagramMatrix (bend P) = matrixAt pack P := by
  ext ⟨a,b⟩ ⟨d,c⟩
  rw [matrixAt, LinearMap.toMatrix'_apply]
  change P (Matrix.single d c 1) a b = P (pack.symm (Pi.single (d,c) (1 : ℂ))) a b
  have he : (Matrix.single d c (1 : ℂ)) = pack.symm (Pi.single (d,c) 1) := by
    ext i j
    change Matrix.single d c (1 : ℂ) i j = (Pi.single (d,c) (1 : ℂ) : X × X → ℂ) (i,j)
    simp [Pi.single_apply, Matrix.single_apply, eq_comm]
  rw [he]

omit [Fintype X] in
theorem bend_reflected {P : Op X →ₗ[ℂ] Op X} (hp : ∀ A, P Aᴴ = (P A)ᴴ) :
    Directed.Reflected (bend P) := by
  intro i j k l
  change P (Matrix.single l k 1) i j = star (P (Matrix.single k l 1) j i)
  rw [← Matrix.conjTranspose_apply, ← hp, Matrix.conjTranspose_single, star_one]

theorem bend_unital {P : Op X →ₗ[ℂ] Op X} (hp : P 1 = 1) (a b : X) :
    (∑ c, bend P (Cover.args a b c c)) = if a = b then 1 else 0 := by
  have hone : (∑ c : X, Matrix.single c c (1 : ℂ)) = (1 : Op X) := by
    ext i j
    simp [Matrix.single_apply, Matrix.sum_apply, Matrix.one_apply, ite_and]
  change (∑ c, P (Matrix.single c c 1) a b) = _
  rw [← Matrix.sum_apply, ← map_sum, hone, hp, Matrix.one_apply]

variable [DecidableEq Y] {V : K → Matrix X Y ℂ}

theorem linear_power (V : K → Matrix X Y ℂ) (m : ℕ) (A : Op X) :
    (linear V ^ m) A = (S V)^[m] A := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, Function.iterate_succ_apply']
    rfl

theorem linear_power_model (h : Supported V) (m : ℕ) :
    matrixAt (coordinates h.target) (linear V ^ m) = model h ^ m := by
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨A, ha⟩ := (coordinates h.target).surjective (Pi.single i (1 : ℂ))
  rw [← ha, matrixAt_apply, linear_power, powers_coordinates]

theorem expectation_model (h : Supported V) :
    matrixAt (coordinates h.target) (expectation h) = limitModel h := by
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨A, ha⟩ := (coordinates h.target).surjective (Pi.single i (1 : ℂ))
  rw [← ha, matrixAt_apply, expectation_coordinates]

theorem projection_iff_diagramMatrix_rank (h : Supported V) (m : ℕ) (hm : 0 < m) :
    IsProjection V ↔
      (diagramMatrix (bend (linear V ^ m))).rank = (diagramMatrix (bend (expectation h))).rank := by
  rw [diagramMatrix_bend, diagramMatrix_bend, matrixAt_rank pack (coordinates h.target),
    matrixAt_rank pack (coordinates h.target), linear_power_model, expectation_model,
    projection_iff_rank h m hm]

theorem power_bend_reflected (V : K → Matrix X Y ℂ) (m : ℕ) :
    Directed.Reflected (bend (linear V ^ m)) := by
  apply bend_reflected
  intro A
  rw [linear_power, linear_power]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact applyK_star _ _

theorem power_bend_balanced (V : K → Matrix X Y ℂ) (m : ℕ) :
    Directed.Balanced (bend (linear V ^ m)) :=
  Directed.reflected_balanced (power_bend_reflected V m)

theorem power_bend_tendsto (h : Supported V) :
    Tendsto (fun m : ℕ => bend (linear V ^ m)) atTop (𝓝 (bend (expectation h))) := by
  apply tendsto_pi_nhds.mpr
  intro p
  unfold bend
  simp only [linear_power]
  exact ((continuous_id.matrix_elem (p (false,false)) (p (false,true))).tendsto _).comp
    (powers_tendsto h _)

end Holant.Channel
