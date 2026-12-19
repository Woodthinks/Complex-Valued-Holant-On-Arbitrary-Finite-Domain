import Holant.PassageSystem
import Holant.PassageNormalize

/-! Expressing a two-incidence reduction in the common bases chosen on
its edges, including a change of orientation at the second incidence. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Passage
open Matrix Channel Cook.Directed Conditional Holant.Channel.Passage
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {C D B J : Type} [Fintype C] [DecidableEq C] [Fintype D]
    [DecidableEq D] [Nonempty D] {base : Bundle C} {S : Set (Gate base D)}
    [Fintype B] [DecidableEq B]
    {X E : J → Type} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
    [∀ j, FiniteDimensional ℝ (E j)]
variable {A : ∀ i, Wire C D B (X i) (E i)} {i j k : J}
    {T : E j →ₗ[ℝ] E i} {W : E k →ₗ[ℝ] E j}

variable {Z L K : Type} [Fintype Z] [Fintype L] [Fintype K] [DecidableEq Z] [DecidableEq L]

omit [DecidableEq Z] in
theorem pull_signal {Y : Type} [Fintype Y] [DecidableEq Y]
    {U : Matrix Z Y ℂ} (hu : Uᴴ * U = 1) (M : Op Y) (hm : Mᵀ = M) :
    expand (bar U)ᴴ (expand U M)ᵀ = M := by
  rw [Register.transpose_expand,hm]
  exact expand_pull (bar_iso hu) _

omit [DecidableEq B] [Nonempty D] [DecidableEq D] in
theorem of_local (b a : Bool) {V : K → Matrix Z L ℂ}
    {U : Matrix B Z ℂ} {F : Matrix B L ℂ}
    {R : Matrix Z (X i) ℂ} {G : Matrix L (X j) ℂ}
    (hr : Rᴴ * R = 1) (hr' : R * Rᴴ = 1)
    (hg : Gᴴ * G = 1) (hg' : G * Gᴴ = 1)
    (eu : (A i).frame b = U * R) (ef : (A j).frame a = F * G)
    (ha : (((A i).place b).pair ((A j).place a)).Allows S
      (expand (U ⊗ₖ F) (choi V))) (hv : Supported V)
    (hs : sigma V = expand R (A i).rho) (ht : sigma (adj V) = (expand G (A j).rho)ᵀ)
    (hx : ∀ x, phi V (expand G ((A j).signal x))ᵀ = expand R ((A i).signal (T x)))
    (hy : ∀ x, phi (adj V) (expand R ((A i).signal x)) =
      (expand G ((A j).signal (LinearMap.adjoint T x)))ᵀ) : Nonempty (Path S A T) := by
  let v := embed Rᴴ (bar G)ᴴ V
  have h1 : (Rᴴ)ᴴ * Rᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose,hr']
  have h2 : ((bar G)ᴴ)ᴴ * (bar G)ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose,← bar_adj,← bar_mul,hg',bar,
      Matrix.conjTranspose_one,Matrix.transpose_one]
  have hl : sigma v = (A i).rho := by
    rw [show v = embed Rᴴ (bar G)ᴴ V from rfl,sigma_embed _ _ _ h2,hs]
    exact expand_pull hr _
  have hm : sigma (adj v) = (A j).rho := by
    rw [show v = embed Rᴴ (bar G)ᴴ V from rfl,embed_adj,sigma_embed _ _ _ h1,ht]
    exact pull_signal hg _ (A j).symmetric
  refine ⟨⟨b,!a,K,v,?_,hl,hm,?_,?_⟩⟩
  · rw [Allowed,Wire.opposite,double_dual,Wire.mirror,eu,ef]
    rw [← expand_choi]
    change (((A i).place b).pair ((A j).place a)).Allows S
      (expand ((U * R) ⊗ₖ bar (bar (F * G))) (choi v))
    rw [bar_bar]
    have he : choi v = expand (Rᴴ ⊗ₖ Gᴴ) (choi V) := by
      rw [← bar_bar (Gᴴ),bar_adj G]
      exact (expand_choi _ _ _).symm
    rw [he,expand_comp,← Matrix.mul_kronecker_mul,Matrix.mul_assoc,hr',
      Matrix.mul_assoc,hg',Matrix.mul_one,Matrix.mul_one]
    exact ha
  · intro x
    have hz : (sigma v).PosDef := hl.symm ▸ (A i).pos
    rw [← pull_signal hg ((A j).signal x) ((A j).flip x),
      embedded h1 h2 hv hz,hx,expand_pull hr]
  intro x
  have hz : (sigma (adj v)).PosDef := hm.symm ▸ (A j).pos
  rw [show v = embed Rᴴ (bar G)ᴴ V from rfl,embed_adj] at hz ⊢
  rw [← expand_pull hr ((A i).signal x),embedded h2 h1 hv.adjoint hz,hy,
    pull_signal hg _ ((A j).flip _)]

end Holant.Pauli.Passage
