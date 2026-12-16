import Holant.ChannelRotation
import Holant.ChannelExpansion
import Holant.ChannelObstruction

/-!
# A nonlocal direction from a nonproduct Gram matrix

On a positive definite matrix logarithms turn all multiplicative
collisions into additive ones. This supplies an exact infinitesimal
operation. A sum of one-wire Hermitian terms exponentiates to a product,
so the given Gram obstruction forces a nonlocal direction.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Mixing

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}

open Gauge Corners
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def realRotate (U : Rot X) (p : X → ℝ) := rotateDiagonal U (fun i => (p i : ℂ))

theorem realRotate_hermitian (U : Rot X) (p : X → ℝ) : (realRotate U p).IsHermitian := by
  rw [Matrix.IsHermitian,realRotate,rotateDiagonal_star]
  exact congrArg _ (funext fun i => by simp)

theorem rotation_exists {M : Op X} (h : M.IsHermitian) :
    ∃ (U : Rot X) (p : X → ℝ), realRotate U p = M :=
  ⟨h.eigenvectorUnitary,h.eigenvalues,h.spectral_theorem.symm⟩

def combine (U : Rot X) (V : Rot Y) : Rot (X × Y) :=
  ⟨U.val ⊗ₖ V.val,Matrix.mem_unitaryGroup_iff.mpr (by
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
      unitary_right U,unitary_right V,Matrix.one_kronecker_one])⟩

theorem rotate_pair (U : Rot X) (V : Rot Y) (p : X → ℂ) (q : Y → ℂ) :
    rotateDiagonal U p ⊗ₖ rotateDiagonal V q =
      rotateDiagonal (combine U V) (fun z => p z.1 * q z.2) := by
  simp only [rotateDiagonal,combine,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,← Matrix.diagonal_kronecker_diagonal]

theorem rotate_local (U : Rot X) (V : Rot Y) (p : X → ℝ) (q : Y → ℝ) :
    realRotate U p ⊗ₖ (1 : Op Y) + (1 : Op X) ⊗ₖ realRotate V q =
      realRotate (combine U V) (fun z => p z.1 + q z.2) := by
  rw [realRotate,realRotate,← rotateDiagonal_one U,← rotateDiagonal_one V,rotate_pair,
    rotate_pair,← rotate_add,realRotate]
  simp only [Pi.one_apply,mul_one,one_mul,Complex.ofReal_add,Pi.add_def]

/-- Local Hermitian directions on two bundles. -/
def Local (H : Op (X × Y)) : Prop :=
  ∃ A : Op X, ∃ B : Op Y, A.IsHermitian ∧ B.IsHermitian ∧
    H = A ⊗ₖ (1 : Op Y) + (1 : Op X) ⊗ₖ B

theorem functional_eq {U V : Rot X} {p q : X → ℝ} (h : realRotate U p = realRotate V q)
    (f : ℝ → ℝ) : realRotate U (f ∘ p) = realRotate V (f ∘ q) := by
  let g : ℂ → ℂ := fun z => f z.re
  have he := rotated_intertwine U V (fun i => (p i : ℂ)) (fun i => (q i : ℂ)) g
    (A := 1) (by rw [Matrix.mul_one,Matrix.one_mul]; exact h)
  rw [Matrix.mul_one,Matrix.one_mul] at he
  exact he

theorem local_exponential {U : Rot (X × Y)} {p : X × Y → ℝ} (h : Local (realRotate U p)) :
    ProductOperator (realRotate U (Real.exp ∘ p)) := by
  obtain ⟨A,B,ha,hb,he⟩ := h
  obtain ⟨V,a,rfl⟩ := rotation_exists ha
  obtain ⟨W,b,rfl⟩ := rotation_exists hb
  rw [rotate_local] at he
  refine ⟨realRotate V (Real.exp ∘ a),realRotate W (Real.exp ∘ b),?_⟩
  rw [functional_eq he,realRotate,realRotate,realRotate,rotate_pair]
  simp only [Function.comp_apply,Real.exp_add,Complex.ofReal_mul]

theorem log_tangent {S : Set (Op X)} (h1 : (1 : Op X) ∈ S)
    (hm : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S) {U : Rot X} {p : X → ℝ}
    (hp : ∀ i, 0 < p i) (hv : tab (realRotate U p) ∈ cone (tab '' S)) :
    realRotate U (Real.log ∘ p) ∈ tangent S := by
  unfold realRotate at hv ⊢
  apply tangent_from_diagonal h1 hm hv
  intro n x y he
  simp only [← Complex.ofReal_prod,Complex.ofReal_inj] at he
  simp only [Function.comp_apply,← Complex.ofReal_sum,Complex.ofReal_inj]
  rw [← Real.log_prod (f := fun i => p (x i)) (fun i _ => (hp _).ne'),
    ← Real.log_prod (f := fun i => p (y i)) (fun i _ => (hp _).ne'),he]

theorem nonlocal_direction {S : Set (Op (X × X))} (h1 : (1 : Op (X × X)) ∈ S)
    (hm : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S)
    {M : Op (X × X)} (hp : M.PosDef) (hn : ¬ProductOperator M)
    (hv : tab M ∈ cone (tab '' S)) :
    ∃ H ∈ tangent S, H.IsHermitian ∧ ¬Local H := by
  let U := hp.isHermitian.eigenvectorUnitary
  let p := hp.isHermitian.eigenvalues
  have hpos : ∀ i, 0 < p i := hp.eigenvalues_pos
  have he : realRotate U p = M := hp.isHermitian.spectral_theorem.symm
  refine ⟨realRotate U (Real.log ∘ p),log_tangent h1 hm hpos (by rw [he]; exact hv),
    realRotate_hermitian U _,fun hl => hn ?_⟩
  have hx := local_exponential hl
  rw [show Real.exp ∘ (Real.log ∘ p) = p from funext fun i => Real.exp_log (hpos i),he] at hx
  exact hx

theorem gram_direction {S : Set (Op (X × X))} (h1 : (1 : Op (X × X)) ∈ S)
    (hm : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S)
    {M : Op (X × X)} (hg : GramObstruction M) (hv : M ∈ S) :
    ∃ H ∈ tangent S, H.IsHermitian ∧ ¬Local H := by
  have hp : (Mᴴ * M).PosDef := by
    apply (Matrix.posSemidef_conjTranspose_mul_self M).posDef_iff_isUnit.mpr
    rw [hg.1.eq]
    exact hg.2.1.mul hg.2.1
  exact nonlocal_direction h1 hm hp hg.2.2 (subset_cone _ ⟨_,hm _ (by rw [hg.1.eq]; exact hv) _ hv,rfl⟩)

end Holant.Channel.Mixing