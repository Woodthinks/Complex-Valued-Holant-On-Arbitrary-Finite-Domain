import Framework.ManyPorts
import Framework.Ambiguity

/-! Joint support of all synchronized m-wire transfers, including
singular transfers. Both matrix factors come from the same wiring. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Framework.Weyl
open Matrix Structure Charge
open scoped ComplexConjugate
variable {D A : Type} [Fintype D] [DecidableEq D] (F : Alphabet D)

def synchronize (M : Matrix (A → D) (A → D) ℂ) :
    Matrix (A → D × D) (A → D × D) ℂ :=
  Matrix.of fun x y => M (Prod.fst ∘ x) (Prod.fst ∘ y) *
    conj (M (Prod.snd ∘ x) (Prod.snd ∘ y))

theorem ordered (G : Cut.Open F A) :
    Cut.transfer (Twin.duplicate F G) = synchronize (Cut.transfer G) := by
  ext x y
  simp only [Cut.transfer,Matrix.of_apply,Twin.duplicate_eval,synchronize]
  congr 3 <;> funext ⟨a,b⟩ <;> cases b <;> rfl

theorem bundle [Field D] [Fintype A] [DecidableEq A]
    {ψ : AddChar D ℂ} (h : ψ.IsPrimitive) (p : (system h).Supplied (bend (F := F)))
    (s t : A → D × D) :
    (∃ M ∈ Cut.ordinary F A, (systemLetters h).many (synchronize M) s t ≠ 0) ↔
      (∑ a, (letter mate (s a)-letter mate (t a))) ∈ computed ψ F := by
  rw [computed_eq h]
  have k := (supply h F p).many_test s t
  refine Iff.trans ?_ k
  constructor
  · rintro ⟨M,⟨G,rfl⟩,z⟩
    exact ⟨Twin.duplicate F G,by rw [ordered];exact z⟩
  rintro ⟨H,u⟩
  exact ⟨_,⟨Twin.recover F H,rfl⟩,by rw [← ordered,Twin.retrace];exact u⟩

end Holant.Framework.Weyl
