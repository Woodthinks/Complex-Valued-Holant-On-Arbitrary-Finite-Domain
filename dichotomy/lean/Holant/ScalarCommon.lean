import Holant.ManyValues

/-! A common nonvanishing refinement for a whole list of balanced
assignments. Pack the list into one tensor product per colour. Cover
separation from zero on this single operator supplies permutations
that make every entry of the list nonzero at once. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace Holant.Many
open Finset Matrix
open scoped Classical
variable {C J D : Type} [Fintype C] [DecidableEq C] [Fintype J] [DecidableEq J]
    [Fintype D] [DecidableEq D]

omit [Fintype D] [Fintype C] [DecidableEq C] [DecidableEq D] [DecidableEq J] in
theorem joint_ne {t : J → Op C D} (hn : ∀ j, t j ≠ 0) : joint t ≠ 0 := by
  have h (j : J) : ∃ x y,t j x y ≠ 0 := by
    by_contra! h
    exact hn j (Matrix.ext h)
  choose x y e using h
  intro hz
  have he := congrArg (fun T : Op C (J → D) => T (fun a j => x j a) (fun a j => y j a)) hz
  exact (prod_ne_zero_iff.mpr (fun i _ => e i)) (show ∏ i, t i (x i) (y i) = 0 from he)

theorem live_sheet (C D : Type) [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] :
    ∃ R : ℕ, ∀ T : Op C D, Balanced T → T ≠ 0 →
      ∃ b : Sheets C, 0 < b.n ∧ b.n ≤ R ∧ b.value T ≠ 0 := by
  obtain ⟨s,h⟩ := finite_covers C D
  refine ⟨∑ b ∈ s,b.n,fun T ht hn => ?_⟩
  have hz : Balanced (0 : Op C D) := by
    intro a x
    simp [stress,pair]
  have he : ∃ b ∈ s, b.value T ≠ b.value (0 : Op C D) := by
    by_contra! bad
    obtain ⟨u,hu⟩ := covers_separate ht hz ((h T 0).mpr bad)
    apply hn
    rw [← turn_inv u T,hu]
    simp [turn]
  obtain ⟨b,hb,he⟩ := he
  have hm : b.n ≠ 0 := by
    intro h0
    have : IsEmpty (Fin b.n) := h0.symm ▸ (inferInstance : IsEmpty (Fin 0))
    exact he (by simp [value_formula])
  have z : b.value (0 : Op C D) = 0 := by
    let i : Fin b.n := ⟨0,Nat.pos_of_ne_zero hm⟩
    rw [value_formula]
    exact sum_eq_zero fun x _ => prod_eq_zero (mem_univ i) rfl
  exact ⟨b,Nat.pos_of_ne_zero hm,single_le_sum (f := Sheets.n) (fun _ _ => Nat.zero_le _) hb,
    he.trans_eq z⟩

theorem simultaneous_sheet (C D J : Type) [Fintype C] [DecidableEq C] [Fintype D]
    [DecidableEq D] [Fintype J] [DecidableEq J] :
    ∃ R : ℕ, ∀ t : J → Op C D, (∀ j, Balanced (t j)) → (∀ j, t j ≠ 0) →
      ∃ b : Sheets C, 0 < b.n ∧ b.n ≤ R ∧ ∀ j, b.value (t j) ≠ 0 := by
  obtain ⟨R,hR⟩ := live_sheet C (J → D)
  refine ⟨R,fun t ht hn => ?_⟩
  obtain ⟨b,hb,hs,e⟩ := hR _ (balanced_joint t ht) (joint_ne hn)
  have hp : ∏ j, b.value (t j) ≠ 0 :=
    (close_joint (fun j _ => t j) b.wire).symm.trans_ne e
  exact ⟨b,hb,hs,fun j => prod_ne_zero_iff.mp hp j (mem_univ _)⟩

end Holant.Many
