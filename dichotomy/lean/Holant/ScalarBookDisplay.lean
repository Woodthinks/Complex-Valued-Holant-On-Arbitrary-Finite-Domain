import Holant.ScalarBookCharacter

/-! In the placed alphabet a book's phase-free vector is the zero-extension
of the book table on the displayed row. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Conditional Slot Change Assembly Cook.Directed
open Channel.Filtration Channel.Filtration.Controlled Channel.Filtration.ReplayOp
open Channel.Filtration.Physical (Input)
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} [DecidableEq D]
  {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
  {pin : (Σ v, I v) ≃ C × Bool} {P : Plan pin A F} (B : P.Viewed)

theorem spin_chart_book (v : V) (a : W.LabelsAt v) :
    Spin.M B.U v * (W.localChart v a * (CutProfile.productFrame (rowFrame F v a))ᴴ) =
      inc ℂ (B.word v a) := by
  ext y x
  have hspin (z : I v → D) : Spin.M B.U v y z =
      ∏ i, B.U ⟨v,i⟩ (y i) (z i) := rfl
  have hchart (z : I v → D) :
      (W.localChart v a * (CutProfile.productFrame (rowFrame F v a))ᴴ) z x =
        ∏ i, Profile.basis (F ⟨v,i⟩) (z i)
          ⟨a i,Slot.Array.group (W.grids v) a x i⟩ :=
    grouped_entry v a x z
  rw [Matrix.mul_apply]
  simp_rw [hspin,hchart,← Finset.prod_mul_distrib]
  let f (i : I v) (z : D) := B.U ⟨v,i⟩ (y i) z *
    Profile.basis (F ⟨v,i⟩) z ⟨a i,Slot.Array.group (W.grids v) a x i⟩
  change (∑ z : I v → D, ∏ i, f i (z i)) = _
  rw [← Fintype.prod_sum f]
  have h (i : I v) : (∑ z, f i z) = if y i = B.word v a x i then 1 else 0 := by
    change (B.U ⟨v,i⟩ * Profile.basis (F ⟨v,i⟩)) (y i)
      ⟨a i,Slot.Array.group (W.grids v) a x i⟩ = _
    rw [B.port]
    rfl
  simp only [h,inc,Matrix.of_apply]
  by_cases h : y = B.word v a x
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one (fun i _ => ite_eq_left (congrFun h i))
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem spin_phaseFree {f : Input ℂ D I} {L : Set ℂ} (v : V) (b : Book F f L v)
    (a : Occupied W f v) :
    Spin.M B.U v *ᵥ b.phaseFree a = inc ℂ (B.word v a.val) *ᵥ b.g a := by
  rw [Book.phaseFree,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc,B.spin_chart_book]

theorem spin_phaseFree_mem {f : Input ℂ D I} {L : Set ℂ} (v : V) (b : Book F f L v)
    (a : Occupied W f v) (y : I v → D) :
    (Spin.M B.U v *ᵥ b.phaseFree a) y ∈ insert 0 L := by
  rw [B.spin_phaseFree]
  by_cases hy : y ∈ Set.range (B.word v a.val)
  · obtain ⟨x,rfl⟩ := hy
    have hs : (inc ℂ (B.word v a.val) *ᵥ b.g a) (B.word v a.val x) = b.g a x := by
      simp [Matrix.mulVec,dotProduct,inc]
    rw [hs]
    exact Or.inr (b.listed a x)
  · have hz : (inc ℂ (B.word v a.val) *ᵥ b.g a) y = 0 := by
      simp only [Matrix.mulVec,dotProduct,inc,Matrix.of_apply]
      exact Finset.sum_eq_zero (fun j _ =>
        by rw [ite_eq_right (fun e => hy ⟨j,e.symm⟩),zero_mul])
    rw [hz]
    exact Or.inl rfl

end Holant.Pauli.Sites.Selection.Plan.Viewed
