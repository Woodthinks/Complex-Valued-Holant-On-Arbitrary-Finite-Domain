import Framework.TraceCuts

/-! A product marginal makes every conditioning on the second set
of sites proportional on the first. All constants are explicit. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Framework.Ports
open scoped ComplexConjugate
variable {A D : Type} [DecidableEq A] [Fintype A] [Fintype D]
variable {f : Table A D} {s t : Finset A}
variable {J : Type} [Fintype J]

theorem Sep.cross (e : Sep f s) (x y : A → D) :
    red f s x x * red f s y y = red f s x y * red f s y x := by
  unfold red
  rw [Finset.sum_mul_sum,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have aux (x y : A → D) (i j : A → D) :
      paste s (paste s x i) (paste s y j) = paste s x j := by
    funext a; by_cases ha : a ∈ s <;> simp [paste,ha]
  have k := e (paste s x i) (paste s y j)
  rw [aux,aux,mul_comm (f (paste s x j))] at k
  rw [mul_mul_mul_comm,mul_mul_mul_comm (f (paste s x i)) (conj (f (paste s y i))),
    ← map_mul,← map_mul,k]

theorem postselect (f : Table A D) (b : J → A → D) (dis : Disjoint s t) (x y : A → D) :
    red (close tᶜ f b) s x y =
      ∑ i, ∑ j, red f (s ∪ t) (paste s x (b i)) (paste s y (b j)) := by
  have eq (x z : A → D) (i : J) :
      paste tᶜ (paste s x z) (b i) = paste (s ∪ t) (paste s x (b i)) z := by
    funext p
    by_cases a : p ∈ s
    · simp [paste,a,Finset.disjoint_left.mp dis a]
    · by_cases c : p ∈ t <;> simp [paste,a,c]
  simp only [red,close,map_sum,Finset.sum_mul_sum,eq]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem exchange_red (sep : Sep (marginal f (s ∪ t)) (both s))
    (x y u v b c d : A → D) :
    red f (s ∪ t) (paste s x b) (paste s y b) *
      red f (s ∪ t) (paste s u c) (paste s v d) =
    red f (s ∪ t) (paste s u b) (paste s v b) *
      red f (s ∪ t) (paste s x c) (paste s y d) := by
  have e (x y a b : A → D) :
      paste s (paste s x a) (paste s y b) = paste s x b := by
    funext i; by_cases h : i ∈ s <;> simp [paste,h]
  have q := sep (pair (paste s x b) (paste s y b)) (pair (paste s u c) (paste s v d))
  rw [paste_pair,paste_pair,e,e,e,e,mul_comm (marginal _ _ (pair (paste s x c) _))] at q
  exact q

variable [Nonempty D]

theorem proportional (b : J → A → D) (dis : Disjoint s t)
    (sep : Sep (marginal f (s ∪ t)) (both s)) (x y u v : A → D) :
    red f s x y * red (close tᶜ f b) s u v =
    red f s u v * red (close tᶜ f b) s x y := by
  apply mul_left_cancel₀ (card_ne A D)
  rw [← mul_assoc,← mul_assoc (Fintype.card (A → D) : ℂ) (red f s u v),
    ← nested f (Finset.subset_union_left (s₂ := t)),← nested f (Finset.subset_union_left (s₂ := t)),
    postselect _ _ dis,postselect _ _ dis,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact exchange_red sep _ _ _ _ _ _ _

theorem reflect_purity (b : J → A → D) (dis : Disjoint s t)
    (sep : Sep (marginal f (s ∪ t)) (both s))
    (nz : close tᶜ f b ≠ 0) (pure : Sep (close tᶜ f b) s) : Sep f s := by
  let v := close tᶜ f b
  obtain ⟨u,hu⟩ := Function.ne_iff.mp nz
  have n : red v s u u ≠ 0 := diag_ne s u hu
  have eq (x y : A → D) :
      red f s x y = red f s u u * red v s x y / red v s u u :=
    (eq_div_iff n).mpr (proportional b dis sep _ _ _ _)
  apply (sep_iff _ _).mpr
  intro x y
  unfold defect
  have p : red v s x x * red v s y y = red v s x y * red v s y x := pure.cross x y
  rw [eq x x,eq y y,eq x y,eq y x,div_mul_div_comm,div_mul_div_comm,
    mul_mul_mul_comm,p,mul_mul_mul_comm (red f s u u) (red v s x y),sub_self]

end Holant.Framework.Ports
