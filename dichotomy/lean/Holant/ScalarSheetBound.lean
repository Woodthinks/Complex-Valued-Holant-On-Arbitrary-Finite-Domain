import Holant.ScalarCommon

/-! Uniformity of the simultaneous nonvanishing bound under arbitrary
finite changes of labels. The polynomial identity test is applied
only to the single joint operator. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace Holant.Many
open Finset Matrix
open scoped Classical
variable {C J D : Type} [Fintype C] [DecidableEq C] [Fintype J] [DecidableEq J]
    [Fintype D] [DecidableEq D]

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]

omit [DecidableEq D] in
theorem sheet_relabel (e : C ≃ X) (g : D ≃ Y) (b : Sheets X) (T : Op C D) :
    b.value (T.submatrix (e.arrowCongr g).symm (e.arrowCongr g).symm) =
      (Sheets.mk b.n (b.wire ∘ e)).value T := by
  rw [value_formula,value_formula]
  let F := (Equiv.refl (Fin b.n)).arrowCongr (e.arrowCongr g)
  symm
  apply Fintype.sum_equiv F
  intro x
  refine prod_congr rfl fun i _ => ?_
  change T (x i) (fun c => x (b.wire (e c) i) c) =
    T ((e.arrowCongr g).symm ((e.arrowCongr g) (x i)))
      (fun c => g.symm (g (x (b.wire (e c) i) (e.symm (e c)))))
  simp only [Equiv.symm_apply_apply]

omit [DecidableEq D] in
theorem transfer_test (e : C ≃ X) (g : D ≃ Y) (T U : Op C D)
    {s : Finset (Sheets X)}
    (h : ∀ P Q : Op X Y,(∀ b : Sheets X,b.value P = b.value Q) ↔
      ∀ b ∈ s,b.value P = b.value Q)
    (b : Sheets C) (hb : b.value T ≠ b.value U) :
    ∃ a : Sheets C, a.n ≤ ∑ i ∈ s,i.n ∧ a.value T ≠ a.value U := by
  by_contra! hn
  have he := (h (T.submatrix (e.arrowCongr g).symm (e.arrowCongr g).symm)
    (U.submatrix (e.arrowCongr g).symm (e.arrowCongr g).symm)).mpr (by
      intro i hi
      rw [sheet_relabel,sheet_relabel]
      exact hn _ (single_le_sum (f := Sheets.n) (fun _ _ => Nat.zero_le _) hi))
  have a := he ⟨b.n,b.wire ∘ e.symm⟩
  rw [sheet_relabel,sheet_relabel] at a
  exact hb (by simpa [Function.comp_assoc] using a)

theorem sheet_bound (D : Type) [Fintype D] [DecidableEq D] (c j : ℕ) :
    ∃ R : ℕ, ∀ (C J : Type) [Fintype C] [DecidableEq C] [Fintype J] [DecidableEq J],
      Fintype.card C ≤ c → Fintype.card J ≤ j → ∀ t : J → Op C D,
      (∀ i, Balanced (t i)) → (∀ i, t i ≠ 0) →
      ∃ b : Sheets C, 0 < b.n ∧ b.n ≤ R ∧ ∀ i, b.value (t i) ≠ 0 := by
  choose s hs using fun i : Fin (c+1) × Fin (j+1) =>
    finite_covers (Fin i.1.val) (Fin i.2.val → D)
  refine ⟨∑ i, ∑ b ∈ s i, b.n,?_⟩
  intro C J _ _ _ _ hc hj t ht hn
  obtain ⟨R,hR⟩ := live_sheet C (J → D)
  obtain ⟨b,hb,_,hv⟩ := hR _ (balanced_joint t ht) (joint_ne hn)
  have z : b.value (0 : Op C (J → D)) = 0 := by
    rw [value_formula]
    exact sum_eq_zero fun _ _ => prod_eq_zero (mem_univ (⟨0,hb⟩ : Fin b.n)) rfl
  let i : Fin (c+1) × Fin (j+1) := (⟨_,Nat.lt_succ_of_le hc⟩,⟨_,Nat.lt_succ_of_le hj⟩)
  obtain ⟨a,ha,e⟩ := transfer_test (Fintype.equivFin C)
    ((Fintype.equivFin J).arrowCongr (Equiv.refl D))
    _ _ (hs i) b (hv.trans_eq z.symm)
  have hp : 0 < a.n := by
    by_contra! h
    have : IsEmpty (Fin a.n) := (Nat.eq_zero_of_le_zero h).symm ▸
      (inferInstance : IsEmpty (Fin 0))
    exact e (by simp [value_formula])
  have hz : a.value (0 : Op C (J → D)) = 0 := by
    rw [value_formula]
    exact sum_eq_zero fun _ _ => prod_eq_zero (mem_univ (⟨0,hp⟩ : Fin a.n)) rfl
  have hu : ∏ l, a.value (t l) ≠ 0 :=
    (close_joint (fun l _ => t l) a.wire).symm.trans_ne (e.trans_eq hz)
  exact ⟨a,hp,ha.trans (single_le_sum (f := fun i => ∑ b ∈ s i, b.n)
    (fun _ _ => Nat.zero_le _) (mem_univ i)),fun l => prod_ne_zero_iff.mp hu l (mem_univ _)⟩

end Holant.Many
