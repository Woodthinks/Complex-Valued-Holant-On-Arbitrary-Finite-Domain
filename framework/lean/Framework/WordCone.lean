import Framework.WordQueries
import Framework.Saturated

/-! The algebraic cone of a fixed dictionary of serial generators. Singular entries are allowed. The degree bound is weakly enlarged to be monotone even for empty state sets. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Framework.Query
open Matrix Rows Interpolation

variable {A D E T : Type} [Fintype D] [DecidableEq D]
variable [Fintype T] [DecidableEq T] [Fintype E]
variable (f : A → Mat D) {M : Mat D}

def words : Submonoid (Mat D) where
  carrier := Set.range (word f)
  one_mem' := ⟨[],rfl⟩
  mul_mem' := by
    rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨u++v,by simp [word]⟩

def generated := total (words f)

theorem member (i : A) : f i ∈ generated f :=
  sub_total (words f) (show f i ∈ words f from ⟨[i],by simp [word]⟩)

theorem criterion : M ∈ generated f ↔ tab M ∈ cone (Set.range (fun w => tab (word f w))) := by
  have e : tab '' (words f : Set (Mat D))=Set.range (fun w => tab (word f w)) := by
    exact (Set.range_comp tab (word f)).symm
  change tab M ∈ cone (tab '' (words f : Set (Mat D))) ↔ _
  rw [e]

def allowance (D : Type) [Fintype D] (n : ℕ) :=
  (Fintype.card D ^ 2+n).choose (Fintype.card D ^ 2)

omit [DecidableEq D] in
theorem cap {a b : ℕ} (h : a ≤ b) : bound D a ≤ allowance D b := by
  unfold allowance bound
  refine le_trans (Nat.choose_le_choose a (Nat.sub_le _ _)) ?_
  have t := Nat.choose_symm (show Fintype.card D^2 ≤ Fintype.card D^2+a by omega)
  rw [Nat.add_sub_cancel_left] at t
  exact t.le.trans (Nat.choose_le_choose _ (Nat.add_le_add_left h _))

theorem batch (h : M ∈ generated f) (E : Type) [Fintype E] :
    ∃ (s : Finset (List A)) (c : s → ℂ),
      s.card ≤ bound D (Fintype.card E) ∧ (∀ i : s, i.val.length ≤ bound D (Fintype.card E)) ∧
      ∀ w : E → D × D, (∏ e, tab M (w e))=
        ∑ i : s, c i * ∏ e, tab (word f i.val) (w e) := by
  obtain ⟨s,k,t,g⟩ := word_sample f (Fintype.card E)
  obtain ⟨c,u⟩ := g M ((criterion f).mp h)
  refine ⟨s,c,k,fun i => t _ i.property,fun w => ?_⟩
  let e := (Fintype.equivFin E).symm
  have a (B : Mat D) : power (Fintype.card E) (tab B) (w ∘ e) = ∏ i, tab B (w i) :=
    e.prod_comp (fun j => tab B (w j))
  simpa only [LinearMap.proj_apply,a] using u (LinearMap.proj (w ∘ e))

end Holant.Framework.Query
