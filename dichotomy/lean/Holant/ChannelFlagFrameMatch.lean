import Holant.ChannelFlagLiftUnit

/-!
# A label-preserving permutation of the occupied coordinates

The matching comes from the nonzero determinant of a change of
orthonormal basis. Only nonzero entries are used to read its labels.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Holant.Channel.Filtration.Controlled
open Matrix Finset
open scoped Classical
variable {D K J : Type} [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K]
    [Fintype J] [DecidableEq J]
    (e : K ↪ D) (p : D → D) (w : J → D) (A : Matrix K J ℂ)

omit [Fintype D] [Fintype J] [DecidableEq J] in
theorem inc_trans (b : J ↪ K) :
    inc ℂ e * inc ℂ b = inc ℂ (b.trans e) := by
  ext i j
  rw [mul_inc]
  rfl

theorem match_basis (hi : Aᴴ * A = 1) (ho : A * Aᴴ = 1)
    (hw : ∀ i j,A i j ≠ 0 → p (e i) = w j) :
    ∃ (g : (Matrix D D ℂ)ˣ) (a : J ↪ D),
      Fiber.Preserves p g ∧ Triangular.dot g = 1 ∧ Set.range a = Set.range e ∧
      (∀ j,p (a j) = w j) ∧ g.val * inc ℂ e * A = inc ℂ a := by
  obtain ⟨b,hb⟩ := (show Link.Map ℂ J K from ⟨A,Aᴴ,ho,hi⟩).matching
  let a := b.toEmbedding
  let H := inc ℂ a * Aᴴ
  have hH : Hᴴ * H = 1 := by
    rw [show H = inc ℂ a * Aᴴ from rfl,Matrix.conjTranspose_mul,inc_star,
      Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc (inc ℂ a)ᵀ,
      inc_left,Matrix.one_mul,ho]
  have hs (i j : K) (h : H i j ≠ 0) : p (e i) = p (e j) := by
    obtain ⟨x,rfl⟩ := b.surjective i
    change (inc ℂ a * Aᴴ) (a x) j ≠ 0 at h
    rw [inc_at,Matrix.conjTranspose_apply] at h
    exact (hw _ _ (hb x)).trans (hw j x (star_ne_zero.mp h)).symm
  let G := fixOutside e H
  have hg : Gᴴ * G = 1 := by
    rw [show G = fixOutside e H from rfl,fixOutside_adj,fixOutside_mul,hH,fixOutside_one]
  have hr := mul_eq_one_comm.mp hg
  let g : (Matrix D D ℂ)ˣ := ⟨G,Gᴴ,hr,hg⟩
  have hu : Fiber.Stays p G := fixOutside_stays e p H hs
  refine ⟨g,a.trans e,⟨hu,?_⟩,hr,?_,fun j => hw _ _ (hb j),?_⟩
  · intro i j he
    exact (hu j i (star_ne_zero.mp he)).symm
  · ext i
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨a j,rfl⟩
    rintro ⟨j,rfl⟩
    exact ⟨b.symm j,congrArg e (b.apply_symm_apply j)⟩
  change fixOutside e H * inc ℂ e * A = _
  rw [fixOutside_inc,Matrix.mul_assoc,show H = inc ℂ a * Aᴴ from rfl,Matrix.mul_assoc,
    hi,Matrix.mul_one,inc_trans]

end Holant.Channel.Filtration.Controlled
