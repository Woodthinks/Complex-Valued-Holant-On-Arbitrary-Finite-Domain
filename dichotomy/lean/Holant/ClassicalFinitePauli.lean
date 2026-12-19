import Holant.ClassicalFiniteProjective
import Holant.ClassicalFlat

/-!
# A common algebraic menu for all registered local bases

The projective exponent of a generalized Pauli basis divides the
cardinality of its group of lines. Normalizing determinant-one lifts
gives frames with a fixed finite menu even when the line labels vary.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli
namespace Projective

open Matrix Channel Gauge FiniteForm
open scoped Classical

variable {X G : Type} [Fintype X] [DecidableEq X] [Fintype G] [AddCommGroup G]
  (T : Projective X G)

theorem period (g : G) : ∃ c : ℂ, T.U g ^ Fintype.card G = c • (1 : Op X) := by
  have a (n : ℕ) : ∃ c : ℂ, T.U g ^ (n+1) = c • T.U ((n+1) • g) := by
    induction n with
    | zero => exact ⟨1,by simp⟩
    | succ n ih =>
      obtain ⟨c,hc⟩ := ih
      obtain ⟨b,_,hb⟩ := T.closed ((n+1) • g) g
      exact ⟨c*b,by rw [pow_succ _ (n+1),hc,Matrix.smul_mul,hb,smul_smul,succ_nsmul _ (n+1)]⟩
  obtain ⟨c,hc⟩ := a (Fintype.card G - 1)
  obtain ⟨b,hb⟩ := T.zero_line
  rw [Nat.sub_add_cancel Fintype.card_pos,card_nsmul_eq_zero,hb,smul_smul] at hc
  exact ⟨_,hc⟩

theorem system : FiniteForm.System (insert 1 (Set.range T.U)) (Fintype.card G) where
  one := Set.mem_insert _ _
  unit := by
    rintro _ (rfl | ⟨g,rfl⟩)
    · rw [Matrix.conjTranspose_one,mul_one]
    exact T.unit g
  mul := by
    rintro A ha B hb
    rcases ha with rfl | ⟨g,rfl⟩
    · exact ⟨B,hb,1,by rw [one_mul,one_smul]⟩
    rcases hb with rfl | ⟨i,rfl⟩
    · exact ⟨_,Set.mem_insert_of_mem _ ⟨g,rfl⟩,1,by rw [mul_one,one_smul]⟩
    obtain ⟨c,_,w⟩ := T.closed g i
    exact ⟨_,Set.mem_insert_of_mem _ ⟨g+i,rfl⟩,c,w⟩
  exponent := by
    rintro _ (rfl | ⟨g,rfl⟩)
    · exact ⟨1,by rw [one_pow,one_smul]⟩
    exact T.period g

def Located (M : Menu) (V : Rot X) (c : G → ℂ) : Prop :=
  ∀ i, c i ≠ 0 ∧ star (c i) * c i = 1 ∧ (c i • T.U i).det = 1 ∧
    ∀ x y, (V.val * (c i • T.U i) * V.valᴴ) x y ∈ M.values

theorem finite_menu (d : ℕ) :
    ∃ M : Menu, ∀ (X G : Type) [Fintype X] [DecidableEq X] [Nonempty X] [Fintype G]
      [AddCommGroup G] (T : Projective X G), Fintype.card X ≤ d →
        ∃ V : Rot X, ∃ c : G → ℂ, T.Located M V c := by
  obtain ⟨M,h⟩ := uniform_projective d (d^2)
  refine ⟨M,?_⟩
  intro X G _ _ _ _ _ T hd
  have g := h X (Fintype.card G) hd Fintype.card_pos
    (T.cardinality.le.trans (Nat.pow_le_pow_left hd _))
  obtain ⟨V,_,w⟩ := g _ Unit (fun _ => ()) T.system (by intros; rfl)
  choose c hc using fun i => w (T.U i) (Set.mem_insert_of_mem _ ⟨i,rfl⟩)
  exact ⟨V,c,hc⟩

end Projective

end Holant.Pauli

