import Holant.MachineRegisteredSeedDescent
import Holant.MachineRegisteredSeedWitness

/-! Turn finite lists of intrinsic projectors into the individual
projective descents used by the transport argument. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Seed
open Matrix
open scoped Classical

theorem card_unit (Ω : Type) [Field Ω] {p : ℕ} [CharP Ω p]
    (E : Type) [Fintype E] [Nonempty E] (small : Fintype.card E < p) :
    (Fintype.card E : Ω) ≠ 0 :=
  fun zero => small.not_ge (Nat.le_of_dvd Fintype.card_pos
    ((CharP.cast_eq_zero_iff Ω p (Fintype.card E)).mp zero))

variable {J₀ J Ω : Type} [Field J₀] [Fintype J₀] [Field J] [Fintype J]
  [Algebra J₀ J] [Field Ω] [Algebra J₀ Ω] [IsAlgClosed Ω]
  {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]

theorem line_descents (θ : J →+* Ω) (g : (∀ i,D i) → Ω) (free : I → Prop)
    (fixed : ∀ x,g x ^ Fintype.card J₀ = g x) {m : ℕ}
    (degree : m.factorial ∣ Module.finrank J₀ J)
    (invertible : ∀ i,free i → ∀ A,Detected g i free A → ∃ R : Matrix (D i) (D i) Ω,R * A = 1)
    (packets : ∀ i,free i →
      ∃ (A : Type) (_ : Fintype A),Fintype.card A ≤ m ∧
      ∃ P : A → Matrix (D i × D i) (D i × D i) Ω,
        ∀ M,Projected g i free M ↔ ∃ a,P a = M) :
    LineDescents θ g free := by
  intro i hi U found
  obtain ⟨R,inverse⟩ := invertible i hi U found
  obtain ⟨A,finite,size,P,all⟩ := packets i hi
  obtain ⟨Q,read⟩ := descend θ g i free fixed size degree P all
  obtain ⟨a,ha⟩ := (all _).mp ⟨U,R,found,inverse,rfl⟩
  exact ⟨R,Q a,inverse,(read a).trans ha⟩

end Holant.Oracle.Chart.Seed
