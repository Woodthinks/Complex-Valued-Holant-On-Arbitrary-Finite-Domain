import Holant.ChannelFlagPacked

/-!
# Filtered changes and their associated graded matrices

A matrix and its inverse respect the two systems of weights. The
equal-weight part preserves products. It is therefore invertible,
including when the systems use different orders of the coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Triangular

open Module Finset Matrix
open scoped Classical

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]


def Down (u v : D → ℝ) (A : Matrix D D K) := ∀ i j, A i j ≠ 0 → v i ≤ u j

def Iso (u v : D → ℝ) (g : (Matrix D D K)ˣ) := Down u v g.val ∧ Down v u g.inv

def cut (u v : D → ℝ) (A : Matrix D D K) : Matrix D D K :=
  Matrix.of fun i j => if v i = u j then A i j else 0

variable {u v w : D → ℝ} {g h : (Matrix D D K)ˣ} {A B : Matrix D D K}

omit [DecidableEq D] in
theorem Down.mul (ha : Down v w A) (hb : Down u v B) : Down u w (A*B) := by
  intro i j h
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero h
  exact (ha _ _ (left_ne_zero_of_mul hk)).trans (hb _ _ (right_ne_zero_of_mul hk))

theorem Iso.mul (hg : Iso v w g) (hh : Iso u v h) : Iso u w (g*h) :=
  ⟨hg.1.mul hh.1, hh.2.mul hg.2⟩

theorem Iso.inv (hg : Iso u v g) : Iso v u g⁻¹ := ⟨hg.2,hg.1⟩

theorem Iso.one (u : D → ℝ) : Iso u u (1 : (Matrix D D K)ˣ) := by
  have he : Down u u (1 : Matrix D D K) := by
    intro i j h
    by_cases e : i = j
    · rw [e]
    · simp [e] at h
  exact ⟨he,he⟩

omit [Fintype D] in
theorem cut_one (u : D → ℝ) : cut u u (1 : Matrix D D K) = 1 := by
  ext i j
  by_cases e : i = j
  · subst j
    simp [cut]
  · simp [cut,e]

omit [Fintype D] [DecidableEq D] in
theorem cut_same {i j : D} (h : cut u v A i j ≠ 0) : v i = u j := by
  by_contra he
  simp [cut,he] at h

omit [DecidableEq D] in
theorem cut_mul (ha : Down v w A) (hb : Down u v B) :
    cut u w (A*B) = cut v w A * cut u v B := by
  ext i j
  by_cases e : w i = u j
  · simp only [cut,Matrix.of_apply,ite_eq_left e,Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    by_cases h₁ : A i k = 0
    · simp [h₁]
    by_cases h₂ : B k j = 0
    · simp [h₂]
    have he := (ha i k h₁).antisymm ((hb k j h₂).trans_eq e.symm)
    rw [ite_eq_left he,ite_eq_left (he.symm.trans e)]
  · rw [Matrix.mul_apply,sum_eq_zero]
    · simp [cut,e]
    intro k _
    by_contra h
    exact e ((cut_same (left_ne_zero_of_mul h)).trans (cut_same (right_ne_zero_of_mul h)))

def Iso.core (hg : Iso u v g) : (Matrix D D K)ˣ where
  val := cut u v g.val
  inv := cut v u g.inv
  val_inv := by rw [← cut_mul hg.1 hg.2,g.val_inv,cut_one]
  inv_val := by rw [← cut_mul hg.2 hg.1,g.inv_val,cut_one]

theorem Iso.core_iso (hg : Iso u v g) : Iso u v hg.core :=
  ⟨fun _ _ h => (cut_same h).le, fun _ _ h => (cut_same h).le⟩

theorem Iso.core_mul (hg : Iso v w g) (hh : Iso u v h) :
    (hg.mul hh).core = hg.core * hh.core := Units.ext (cut_mul hg.1 hh.1)

theorem Iso.entry (hg : Iso u v g) {a : Bool} {i j : D}
    (h : Fiber.entry g a i j ≠ 0) : signed a (v i) ≤ signed a (u j) := by
  cases a
  · exact hg.1 i j h
  · exact neg_le_neg (hg.2 j i h)

theorem Iso.entry_core (hg : Iso u v g) (a : Bool) (i j : D) :
    Fiber.entry hg.core a i j =
      if signed a (v i) = signed a (u j) then Fiber.entry g a i j else 0 := by
  cases a <;> simp [Fiber.entry,Iso.core,cut,signed,eq_comm]


end Triangular

end Holant.Channel.Filtration