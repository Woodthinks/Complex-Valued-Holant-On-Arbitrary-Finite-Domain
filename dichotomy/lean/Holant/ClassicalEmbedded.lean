import Holant.ClassicalUnits

/-!
# Interior splits of maximal physical registers

A retained matched cut with left slices confined to one old
factor determines a pair of smaller factors. The first new factor
has exactly the shared action of the cut on its parent block.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot

open Center Conditional MatchedSpace

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] [Nonempty B]
  {U : Matrix X (A × B) ℂ} (M : Blocks X Y) (j : Fin M.n)

theorem inherited (hu : Uᴴ * U = 1) (hb : U * Uᴴ = block M j)
    (hs : sector M j ≤ LinearMap.range (action U)) :
    ∃ (F : M.A j → M.A j → Op A), UnitsOn F ∧
      ∀ a d, action U (F a d) = M.shared j a d := by
  choose F hF using (fun a d : M.A j => unweight M j hu hb hs (Matrix.single a d 1))
  have hf (a d) : action U (F a d) = M.shared j a d :=
    (hF a d).trans (chart_shared M j a d)
  refine ⟨F,⟨?_,?_,?_,?_⟩,hf⟩
  · apply faithful hu
    rw [map_sum,action_one,hb,block_shared]
    simp only [hf]
  · intro a b c d
    apply faithful hu
    rw [← action_mul hu,hF,hF,action_mul (chart_iso M j)]
    by_cases he : b = c
    · subst c
      rw [Matrix.single_mul_single_same,one_mul,ite_eq_left rfl,hF]
    rw [ite_eq_right he,map_zero,Matrix.single_mul_single_of_ne _ _ _ _ he,map_zero]
  · intro a d
    apply faithful hu
    rw [← action_star,hF,action_star,Matrix.conjTranspose_single,star_one,hF]
  intro a hz
  have he := hF a a
  rw [hz,map_zero] at he
  let _ := amplitude_nonempty (M.beta j)
  have ht := faithful (chart_iso M j) (he.symm.trans (map_zero _).symm)
  simpa using congrArg (fun W => W a a) ht

structure Split (U : Matrix X (A × B) ℂ) (M : Blocks X Y) (j : Fin M.n) where
  n : ℕ
  positive : 0 < n
  V : Matrix A (M.A j × Fin n) ℂ
  iso : Vᴴ * V = 1
  onto : V * Vᴴ = 1
  unit : ∀ a d, action U (action V (Matrix.single a d 1)) = M.shared j a d

theorem split (hu : Uᴴ * U = 1) (hb : U * Uᴴ = block M j)
    (hs : sector M j ≤ LinearMap.range (action U)) :
    Nonempty (Split U M j) := by
  obtain ⟨F,hf,hg⟩ := inherited M j hu hb hs
  obtain ⟨i⟩ := amplitude_nonempty (M.eta j)
  obtain ⟨n,T,ht,hp,hn⟩ := hf.primitive i
  exact ⟨n,hn,UnitsOn.grid F i T,hf.iso i T ht hp,hf.onto i T hp,
    fun a d => by rw [hf.unit i T hp,hg]⟩

end Slot

end Holant.Pauli

