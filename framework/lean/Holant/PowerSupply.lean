import Holant.Pieces

/-! A uniform supply of finitely many group elements up to positive powers.
The choice of an irreducible piece is made across all finitely generated
subgroups. In a larger finitely generated subgroup only finitely many
distinct translates of its closure occur. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Interpolation

open MvPolynomial
variable {G I : Type} {p : G → I → ℂ}

def Compatible (p : G → I → ℂ) (u : G → G) : Prop :=
  ∃ f : (I → ℂ) → I → ℂ, (∀ i, Regular (fun x => f x i)) ∧ ∀ x, f (p x) = p (u x)

theorem Compatible.pull {u : G → G} (hu : Compatible p u) (P : MvPolynomial I ℂ) :
    ∃ Q : MvPolynomial I ℂ, ∀ x, eval (p x) Q = eval (p (u x)) P := by
  obtain ⟨f,hf,he⟩ := hu
  obtain ⟨Q,hQ⟩ := Regular.eval hf P
  exact ⟨Q,fun x => by simp only [hQ,he]⟩

theorem Compatible.prime {u : G → G} (hu : Compatible p u) {S : Set G}
    (h : (equations p S).IsPrime) : (equations p (u '' S)).IsPrime := by
  apply Ideal.isPrime_iff.mpr
  refine ⟨eqs_ne_top _ ((prime_nonempty _ h).image _), fun {f g} hfg => ?_⟩
  obtain ⟨F,hF⟩ := hu.pull f
  obtain ⟨H,hH⟩ := hu.pull g
  have hmul : F*H ∈ equations p S := by
    intro x hx
    rw [map_mul,hF,hH,← map_mul]
    exact hfg _ ⟨x,hx,rfl⟩
  rcases h.mem_or_mem hmul with he|he
  · left
    rintro _ ⟨x,hx,rfl⟩
    exact (hF x).symm.trans (he x hx)
  · right
    rintro _ ⟨x,hx,rfl⟩
    exact (hH x).symm.trans (he x hx)

theorem Compatible.transport {u : G → G} (hu : Compatible p u) {S T : Set G}
    (h : equations p S ≤ equations p T) :
    equations p (u '' S) ≤ equations p (u '' T) := by
  intro f hf
  obtain ⟨F,hF⟩ := hu.pull f
  have hm : F ∈ equations p S := fun x hx => (hF x).trans (hf _ ⟨x,hx,rfl⟩)
  rintro _ ⟨x,hx,rfl⟩
  exact (hF x).symm.trans (h hm x hx)

variable [Group G]

structure BiRegular (p : G → I → ℂ) : Prop where
  left : ∀ a, Compatible p (fun x => a*x)
  right : ∀ a, Compatible p (fun x => x*a)

def small (S : Set G) : Prop := ∃ s : Finset G, S ⊆ (Subgroup.closure (s : Set G) : Set G)

theorem small_translate {S : Set G} (h : small S) (x : G) :
    small ((fun y => x*y) '' S) := by
  classical
  obtain ⟨s,hs⟩ := h
  refine ⟨insert x s,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact Subgroup.mul_mem _ (Subgroup.subset_closure (Finset.mem_insert_self x s))
    (Subgroup.closure_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)) (hs hy))

theorem undo_translate (x : G) (S : Set G) :
    (fun y => x⁻¹*y) '' ((fun y => x*y) '' S) = S := by
  rw [Set.image_image]
  simp

theorem translate_maximal (h : BiRegular p) {P : Set G → Prop}
    (htp : ∀ S, P S → ∀ x, P ((fun y => x*y) '' S)) {S : Set G}
    (hm : ∀ T, P T → (equations p T).IsPrime → equations p T ≤ equations p S →
        equations p S ≤ equations p T)
    {T : Set G} (ht : P T) (hp : (equations p T).IsPrime) (x : G)
    (hle : equations p T ≤ equations p ((fun y => x*y) '' S)) :
    equations p T = equations p ((fun y => x*y) '' S) := by
  apply le_antisymm hle
  have hback := (h.left x⁻¹).transport hle
  rw [undo_translate] at hback
  have hforward := (h.left x).transport (hm _ (htp _ ht x⁻¹)
    ((h.left _).prime hp) hback)
  have e := undo_translate x⁻¹ T
  rw [inv_inv] at e
  rwa [e] at hforward

theorem period_of_piece [Fintype I] (h : BiRegular p) {P : Set G → Prop}
    (htp : ∀ S, P S → ∀ x, P ((fun y => x*y) '' S)) {S : Set G} (hp : (equations p S).IsPrime)
    (hm : ∀ T, P T → (equations p T).IsPrime → equations p T ≤ equations p S →
        equations p S ≤ equations p T) (x : G)
    (hs : ∃ U : Set G, (∀ T ⊆ U, P T) ∧ ∀ n : ℕ, ∀ y ∈ S, x^n * y ∈ U) :
    ∃ n : ℕ, 0 < n ∧ equations p ((fun y => x^n*y) '' S) = equations p S := by
  classical
  obtain ⟨U,hu,hU⟩ := hs
  obtain ⟨t,ht,hcov⟩ := finite_pieces p U
  have he (n : ℕ) : ∃ Z : t, equations p Z.val = equations p ((fun y => x^n*y) '' S) := by
    have hc : ∀ z ∈ ((fun y => x^n*y) '' S), ∃ T ∈ t, z ∈ T := by
      rintro _ ⟨y,hy,rfl⟩
      exact hcov _ (hU n y hy)
    obtain ⟨T,hT,hle⟩ := inside_piece p ((h.left (x^n)).prime hp) t hc
    exact ⟨⟨T,hT⟩,translate_maximal h htp hm (hu T (ht T hT).1) (ht T hT).2 _ hle⟩
  choose f hf using he
  have rep : ∃ i j, i < j ∧ f i = f j := by
    obtain ⟨a,b,hne,e⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨a,b,h,e⟩
    · exact ⟨b,a,h,e.symm⟩
  obtain ⟨i,j,hij,heq⟩ := rep
  have e : equations p ((fun y => x^j*y) '' S) = equations p ((fun y => x^i*y) '' S) := by
    rw [← hf j,← hf i,heq]
  have eq : (fun y => (x^i)⁻¹*y) '' ((fun y => x^j*y) '' S) =
      (fun y => x^(j-i)*y) '' S := by
    rw [Set.image_image]
    conv => lhs; arg 1; ext y; rw [show x^j = x^i * x^(j-i) by rw [← pow_add,Nat.add_sub_of_le hij.le],
      mul_assoc,inv_mul_cancel_left]
  refine ⟨j-i,Nat.sub_pos_of_lt hij,?_⟩
  have h₁ := (h.left (x^i)⁻¹).transport e.le
  have h₂ := (h.left (x^i)⁻¹).transport e.ge
  rw [eq,undo_translate] at h₁ h₂
  exact le_antisymm h₁ h₂

theorem period_of_maximal [Fintype I] (h : BiRegular p) {S : Set G} (hs : small S)
    (hp : (equations p S).IsPrime)
    (hm : ∀ T, small T → (equations p T).IsPrime → equations p T ≤ equations p S →
        equations p S ≤ equations p T) (x : G) :
    ∃ n : ℕ, 0 < n ∧ equations p ((fun y => x^n*y) '' S) = equations p S := by
  classical
  obtain ⟨s,hS⟩ := hs
  let U := Subgroup.closure ((insert x s : Finset G) : Set G)
  have hx : x ∈ U := Subgroup.subset_closure (Finset.mem_insert_self x s)
  have hsu : S ⊆ (U : Set G) :=
    fun _ hy => Subgroup.closure_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)) (hS hy)
  apply period_of_piece h (fun _ h => small_translate h) hp hm x
  exact ⟨U,fun _ ht => ⟨insert x s,ht⟩,fun n _ hy => U.mul_mem (U.pow_mem hx n) (hsu hy)⟩

theorem powers_supply [Fintype I] (h : BiRegular p) :
    ∃ s : Finset G, ∀ x : G, ∃ n : ℕ, 0 < n ∧
      ∀ k : ℕ, p ((x ^ n) ^ k) ∈ hull (p '' (Subgroup.closure (s : Set G) : Set G)) := by
  have h1 : small ({1} : Set G) :=
    ⟨∅,Set.singleton_subset_iff.mpr (Subgroup.one_mem _)⟩
  obtain ⟨S,hs,hp,hm⟩ := maximal_piece p small ⟨{1},h1,eqs_singleton p _⟩
  obtain ⟨s,hS⟩ := hs
  obtain ⟨a,ha⟩ := prime_nonempty p hp
  refine ⟨s,fun x => ?_⟩
  obtain ⟨n,hn,he⟩ := period_of_maximal h ⟨s,hS⟩ hp hm x
  refine ⟨n,hn,fun k => ?_⟩
  have hi (k : ℕ) : equations p S ≤ equations p ((fun y => (x^n)^k*y) '' S) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have ht := (h.left (x^n)).transport ih
      rw [Set.image_image,he] at ht
      simpa only [pow_succ', mul_assoc] using ht
  have hs' : (fun y => y*a⁻¹) '' S ⊆ (Subgroup.closure (s : Set G) : Set G) := by
    rintro _ ⟨y,hy,rfl⟩
    exact Subgroup.mul_mem _ (hS hy) (Subgroup.inv_mem _ (hS ha))
  have hir := (eqs_anti p hs').trans ((h.right a⁻¹).transport (hi k))
  exact (eqs_le_iff p).mp hir _ ⟨_,⟨a,ha,rfl⟩,mul_inv_cancel_right _ _⟩

end Holant.Interpolation
