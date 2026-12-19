import Holant.WeightPattern

/-! Prices on edges and centered constant offsets at the vertices. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight

open Finset
open scoped Classical

variable {W C D : Type} {I A : W → Type}
namespace Pattern
variable (P : Pattern C D I A)
variable [Fintype W] [Fintype C] [Fintype D] [∀ v, Fintype (I v)]
  {K : Type} [Field K] (L : C → Submodule ℚ (D → ℚ))

def change (K : Type) [Field K] : (C → D → K) →ₗ[K] ((Σ v,A v) → K) where
  toFun := P.delta
  map_add' z w := by
    ext x
    simp only [delta,Pi.add_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> ring
  map_smul' r z := by
    ext x
    simp only [delta,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    apply sum_congr rfl
    intro i _
    split <;> ring

def offset (h : W → K) : (Σ v,A v) → K := fun x => h x.1

def moves : Submodule ℚ ((Σ v,A v) → ℚ) where
  carrier := {t | ∃ (a : W → ℚ) (z : C → D → ℚ), ∑ v, a v = 0 ∧
    (∀ c, z c ∈ L c) ∧ t = offset a + P.change ℚ z}
  zero_mem' := by
    refine ⟨0,0,by simp,fun c => (L c).zero_mem,?_⟩
    rw [map_zero,add_zero]
    rfl
  add_mem' := by
    rintro _ _ ⟨a,z,ha,hz,rfl⟩ ⟨b,w,hb,hw,rfl⟩
    refine ⟨a+b,z+w,?_,fun c => (L c).add_mem (hz c) (hw c),?_⟩
    · simp only [Pi.add_apply,sum_add_distrib,ha,hb,zero_add]
    rw [map_add]
    exact add_add_add_comm _ _ _ _
  smul_mem' := by
    rintro a _ ⟨b,w,hb,hw,rfl⟩
    refine ⟨a • b,a • w,?_,fun c => (L c).smul_mem _ (hw c),?_⟩
    · simp only [Pi.smul_apply,← smul_sum,hb,smul_zero]
    rw [map_smul,smul_add]
    rfl

omit [Fintype W] [Fintype C] [Fintype D] in
theorem change_lift (z : C → D → ℚ) :
    lift (P.change ℚ z) = P.change ℝ (fun c => lift (z c)) := by
  ext x
  simp only [lift,change,LinearMap.coe_mk,AddHom.coe_mk,delta,Rat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp

omit [Fintype C] [Fintype D] in
theorem pure_change (z : C → D → ℚ) (hz : ∀ c, z c ∈ L c) :
    P.change ℚ z ∈ P.moves L :=
  ⟨0,z,by simp,hz,(zero_add _).symm⟩

omit [Fintype C] [Fintype D] in
theorem pure_offset (a : W → ℚ) (ha : ∑ v, a v = 0) :
    offset a ∈ P.moves L :=
  ⟨a,0,ha,fun c => (L c).zero_mem,by rw [map_zero,add_zero]⟩

def inject (c : C) : (D → K) →ₗ[K] (C → D → K) where
  toFun u j := if j = c then u else 0
  map_add' u v := by ext j i; by_cases e : j = c <;> simp [e]
  map_smul' r u := by ext j i; by_cases e : j = c <;> simp [e]

omit [Fintype C] [Fintype D] in
theorem one_change (c : C) (u : D → ℝ) (hu : u ∈ extend (L c)) :
    P.change ℝ (inject c u) ∈ extend (P.moves L) := by
  induction hu using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w,hw,rfl⟩ := hy
    have he : inject c (lift w) = (fun j => lift (inject c w j)) := by
      ext j i
      by_cases hj : j = c <;> simp [inject,hj,lift]
    rw [he,← P.change_lift]
    apply lift_mem
    apply P.pure_change
    intro j
    by_cases hj : j = c
    · subst j
      simpa [inject] using hw
    simp [inject,hj]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul,map_smul]; exact Submodule.smul_mem _ _ hx

omit [Fintype D] in
theorem all_changes (z : C → D → ℝ) (hz : ∀ c, z c ∈ extend (L c)) :
    P.delta z ∈ extend (P.moves L) := by
  have eq : z = ∑ c, inject c (z c) := by
    funext j
    simp [Finset.sum_apply,inject]
  change (P.change ℝ) z ∈ _
  rw [eq,map_sum]
  exact Submodule.sum_mem _ fun c _ => P.one_change L c _ (hz c)

end Pattern
end Holant.Weight
