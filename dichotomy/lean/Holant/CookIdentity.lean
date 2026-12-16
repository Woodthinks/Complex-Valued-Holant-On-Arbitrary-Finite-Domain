import Holant.CookScale
import Holant.ShapePorts

/-! Identity blocks on arbitrary target bundles. Surplus wire positions
are closed independently, hence contribute a nonzero natural scalar. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Bundle

variable {C D W : Type} {A B E : Bundle C}

def reserve (A B : Bundle C) (n : ℕ) : Bundle C where
  port c := Fin (n * Fintype.card (A.port c) - Fintype.card (B.port c))

theorem Block.reserve_match [Fintype W] (n : ℕ)
    (h : Fintype.card W = n) (j : ∀ c, W × A.port c ≃ E.port c ⊕ B.port c) :
    Nonempty (Match E (reserve A B n)) := by
  refine ⟨fun c => Fintype.equivOfCardEq ?_⟩
  have k := Fintype.card_congr (j c)
  rw [Fintype.card_prod,h,Fintype.card_sum] at k
  change Fintype.card (E.port c) = Fintype.card (Fin (n * Fintype.card (A.port c) - Fintype.card (B.port c)))
  rw [Fintype.card_fin,k,Nat.add_sub_cancel]

variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

theorem Block.identity_value [Fintype W]
    (j : ∀ c, W × A.port c ≃ E.port c ⊕ B.port c) :
    (Block.mk (fun _ => (1 : Gate A D)) j j).value id =
      (Fintype.card (State E D) : ℂ) • (1 : Gate B D) := by
  ext x y
  simp only [value,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,id_eq]
  by_cases e : x = y
  · subst y
    simp
  rw [ite_eq_right e,mul_zero]
  apply Finset.sum_eq_zero
  intro z _
  by_contra h
  apply e
  funext c p
  obtain ⟨⟨w,q⟩,hw⟩ := (j c).surjective (.inr p)
  have eq : coordinates j z x w = coordinates j z y w := by
    by_contra hne
    exact (Finset.prod_ne_zero_iff.mp h w (Finset.mem_univ _)) (ite_eq_right hne)
  simpa only [coordinates,hw,Sum.elim_inr] using congrFun (congrFun eq c) q

variable [Nonempty D] {S : Set (Gate A D)}

theorem identity_multiple (B : Bundle C) (one : 1 ∈ S)
    (h : ∀ c, Nonempty (A.port c)) :
    ∃ n : ℕ, 0 < n ∧ (n : ℂ) • (1 : Gate B D) ∈ realized B S := by
  let n := ∑ c, Fintype.card (B.port c)
  have bound (c : C) : Fintype.card (B.port c) ≤ n * Fintype.card (A.port c) := by
    have h₀ : Fintype.card (B.port c) ≤ n :=
      Finset.single_le_sum (f := fun d => Fintype.card (B.port d)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ c)
    exact h₀.trans (Nat.le_mul_of_pos_right _ (Fintype.card_pos_iff.mpr (h c)))
  let E := reserve A B n
  let j : ∀ c, Fin n × A.port c ≃ E.port c ⊕ B.port c :=
    fun c => Fintype.equivOfCardEq (by
      simp [E,reserve,Nat.sub_add_cancel (bound c)])
  exact ⟨Fintype.card (State E D),Fintype.card_pos,Fin n,inferInstance,E,
    ⟨fun _ => 1,j,j⟩,fun _ => one,Block.identity_value j⟩

theorem realized_one (B : Bundle C) (one : 1 ∈ S) (h : ∀ c, Nonempty (A.port c)) :
    ∃ a : ℂ, a ≠ 0 ∧ a • (1 : Gate B D) ∈ realized B S := by
  obtain ⟨n,hn,p⟩ := identity_multiple B one h
  exact ⟨n,Nat.cast_ne_zero.mpr hn.ne',p⟩

end Holant.Cook.Directed
