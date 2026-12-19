import Holant.MachineRegisteredPadding

/-! A retained cut remains a cut on the padded carrier used by the
formal route tables. Invalid spin indices give zero entries. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Transfer.RegisteredCycle

open scoped Classical

variable {X Y A K : Type} [Zero K] (left : X ↪ A) (right : Y ↪ A)

def padPair (M : Matrix X Y K) : Matrix A A K := fun a b =>
  if ha : a ∈ Set.range left then
    if hb : b ∈ Set.range right then
      M ((Equiv.ofInjective left left.injective).symm ⟨a,ha⟩)
        ((Equiv.ofInjective right right.injective).symm ⟨b,hb⟩)
    else 0
  else 0

theorem padPair_at (M : Matrix X Y K) (a : X) (b : Y) :
    padPair left right M (left a) (right b) = M a b := by
  unfold padPair
  rw [dite_eq_left ⟨a,rfl⟩,dite_eq_left ⟨b,rfl⟩,Equiv.ofInjective_symm_apply,Equiv.ofInjective_symm_apply]

section Cut

variable {V E K' : Type} {I : V → Type} {D : E → Type} [CommSemiring K']
  (pin : (Σ v, I v) ≃ E × Bool) (spin : ∀ e, D e ↪ A)
  (row : ∀ v, (∀ i : I v, D (pin ⟨v,i⟩).1) → K')
  (v : V) (pos : Bool → I v)
  (M : Matrix (D (pin ⟨v,pos false⟩).1) (D (pin ⟨v,pos true⟩).1) K')

private theorem bad_pair (x y : I v → A)
    (same : ∀ i, (∀ b : Bool, i ≠ pos b) → x i = y i)
    (hx : ¬∀ i, x i ∈ Set.range (localSpin pin spin v i))
    (hy : ∀ i, y i ∈ Set.range (localSpin pin spin v i)) :
    padPair (localSpin pin spin v (pos false)) (localSpin pin spin v (pos true)) M
      (x (pos false)) (x (pos true)) = 0 := by
  by_cases a : x (pos false) ∈ Set.range (localSpin pin spin v (pos false))
  · by_cases b : x (pos true) ∈ Set.range (localSpin pin spin v (pos true))
    · apply (hx fun i => ?_).elim
      by_cases hf : i = pos false
      · exact hf.symm ▸ a
      by_cases ht : i = pos true
      · exact ht.symm ▸ b
      have h (b : Bool) : i ≠ pos b := by cases b <;> assumption
      rw [same i h]
      exact hy i
    · rw [padPair,dite_eq_left a,dite_eq_right b]
  · rw [padPair,dite_eq_right a]

theorem padded_cut
    (cut : ∀ x y : ∀ i : I v, D (pin ⟨v,i⟩).1,
      (∀ i, (∀ b : Bool, i ≠ pos b) → x i = y i) →
      row v x * M (y (pos false)) (y (pos true)) = row v y * M (x (pos false)) (x (pos true)))
    (x y : I v → A) (same : ∀ i, (∀ b : Bool, i ≠ pos b) → x i = y i) :
    let N := padPair (localSpin pin spin v (pos false)) (localSpin pin spin v (pos true)) M
    padded pin spin row v x * N (y (pos false)) (y (pos true)) =
      padded pin spin row v y * N (x (pos false)) (x (pos true)) := by
  by_cases hx : ∀ i, x i ∈ Set.range (localSpin pin spin v i)
  · by_cases hy : ∀ i, y i ∈ Set.range (localSpin pin spin v i)
    · dsimp only
      rw [padded,dite_eq_left hx,padded,dite_eq_left hy,padPair,dite_eq_left (hy (pos false)),
        dite_eq_left (hy (pos true)),padPair,dite_eq_left (hx (pos false)),dite_eq_left (hx (pos true))]
      let read (z : I v → A) (hz : ∀ i, z i ∈ Set.range (localSpin pin spin v i)) (i : I v) :=
        (Equiv.ofInjective _ (localSpin pin spin v i).injective).symm ⟨z i,hz i⟩
      exact cut (read x hx) (read y hy) (fun i hi =>
        congrArg (Equiv.ofInjective _ (localSpin pin spin v i).injective).symm (Subtype.ext (same i hi)))
    · dsimp only
      rw [show padded pin spin row v y = 0 from dite_eq_right hy,
        bad_pair pin spin v pos M y x (fun i hi => (same i hi).symm) hy hx,mul_zero,zero_mul]
  · by_cases hy : ∀ i, y i ∈ Set.range (localSpin pin spin v i)
    · dsimp only
      rw [show padded pin spin row v x = 0 from dite_eq_right hx,
        bad_pair pin spin v pos M x y same hx hy,zero_mul,mul_zero]
    · dsimp only
      rw [show padded pin spin row v x = 0 from dite_eq_right hx,
        show padded pin spin row v y = 0 from dite_eq_right hy,zero_mul,zero_mul]

end Cut
end Holant.Oracle.Transfer.RegisteredCycle
