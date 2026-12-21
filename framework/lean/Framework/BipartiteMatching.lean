import Framework.Subdivision

/-! The two sides of a colored layout have equal numbers of slots. Conversely any such balance admits a matching by a bijection of the two subsets of slots. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Plans


variable {I V E : Type} {r : I → ℕ} {l : V → I}

def sign (b : Bool) : ℤ := if b then 1 else -1

theorem opposite (b : Bool) : sign (!b) = -sign b := by cases b <;> decide

variable [Fintype V]

def excess (r : I → ℕ) (l : V → I) (s : V → Bool) : ℤ :=
  ∑ v, r (l v) * sign (s v)

theorem total (r : I → ℕ) (l : V → I) (s : V → Bool) :
    (∑ i : Slots r l, sign (s i.1))=excess r l s := by
  simp [Slots,Fintype.sum_sigma,excess]

theorem balanced [Fintype E] {p : Layout r l E} {s : V → Bool} (k : Colored p s) :
    excess r l s=0 := by
  rw [← total]
  calc
    _ = ∑ i, sign (p i).2 := Fintype.sum_congr _ _ fun j => congrArg sign (k j)
    _ = ∑ i : E × Bool, sign i.2 := p.sum_comp (fun i => sign i.2)
    _ = 0 := by simp [Fintype.sum_prod_type,sign]

abbrev Lower (s : V → Bool) (r : I → ℕ) (l : V → I) := {i : Slots r l // s i.1=false}
abbrev Upper (s : V → Bool) (r : I → ℕ) (l : V → I) := {i : Slots r l // ¬s i.1=false}

theorem equal_halves {s : V → Bool} (k : excess r l s=0) :
    Fintype.card (Upper s r l)=Fintype.card (Lower s r l) := by
  rw [← total,← Fintype.sum_subtype_add_sum_subtype (fun i => s i.1=false)] at k
  have b (j : Upper s r l) : sign (s j.val.1)=1 := by
    rw [Bool.eq_true_of_not_eq_false j.property];rfl
  have a (j : Lower s r l) : sign (s j.val.1)= -1 := by rw [j.property];rfl
  rw [Fintype.sum_congr _ _ a,Fintype.sum_congr _ _ b] at k
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_neg,mul_one] at k
  omega

def matchEnds {s : V → Bool} (k : excess r l s=0) : Layout r l (Lower s r l) :=
  (Equiv.sumCompl (fun i : Slots r l => s i.1=false)).symm.trans
    ((Equiv.sumCongr (Equiv.refl _) (Fintype.equivOfCardEq (equal_halves k))).trans (pair _))

theorem colored_match {s : V → Bool} (k : excess r l s=0) : Colored (matchEnds k) s := by
  intro i
  obtain ⟨j,rfl⟩ := (Equiv.sumCompl (fun i : Slots r l => s i.1=false)).surjective i
  simp only [matchEnds,Equiv.trans_apply,Equiv.symm_apply_apply]
  cases j with
  | inl j => exact j.property
  | inr j => exact Bool.eq_true_of_not_eq_false j.property

end Holant.Framework.Plans
