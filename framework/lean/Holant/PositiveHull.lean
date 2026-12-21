import Holant.GroupSupply

/-! Positive words already interpolate every inverse. We first prove this
for the unscaled Zariski closure and then record the product laws for cones. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Interpolation

variable {G I : Type} [Group G] [Fintype I] {p : G → I → ℂ}

def positive (x : G) : Set G := Set.range fun k : ℕ => x^(k+1)

theorem positive_hull (h : BiRegular p) (x : G) :
    p 1 ∈ hull (p '' positive x) ∧ p x⁻¹ ∈ hull (p '' positive x) := by
  classical
  let S (n : ℕ) : Set G := Set.range fun k : ℕ => x^(n+k)
  let e (n : ℕ) := equations p (S n)
  have hn : (Set.range e).Nonempty := ⟨_,Set.mem_range_self 0⟩
  obtain ⟨n,he⟩ := wellFounded_gt.min_mem (Set.range e) hn
  have heq : e (n+2) ≤ e n := by
    have hle : e n ≤ e (n+2) := by
      apply eqs_anti
      rintro _ ⟨k,rfl⟩
      exact ⟨2+k,by simp only [Nat.add_assoc]⟩
    apply le_of_eq
    symm
    refine eq_of_le_of_not_lt hle ?_
    rw [he]
    exact wellFounded_gt.not_lt_min (Set.range e) (Set.mem_range_self (n+2))
  have heta : x^n ∈ S n := ⟨0,by simp⟩
  have aux (a : G) (b : ℕ) (ha : a * x^(n+2) = x^(b+1)) :
      p (a*x^n) ∈ hull (p '' positive x) := by
    have hs : (fun y => a*y) '' S (n+2) ⊆ positive x := by
      rintro _ ⟨_,⟨k,rfl⟩,rfl⟩
      refine ⟨b+k,?_⟩
      dsimp only
      rw [pow_add x (n+2),← mul_assoc,ha,← pow_add]
      congr 1
      omega
    have hl := (eqs_anti p hs).trans ((h.left a).transport heq)
    exact (eqs_le_iff p).mp hl _ ⟨_,heta,rfl⟩
  constructor
  · have e₁ := aux (x^n)⁻¹ 1 (by rw [pow_add,inv_mul_cancel_left])
    rwa [inv_mul_cancel] at e₁
  · have e₂ := aux (x^(n+1))⁻¹ 0 (by rw [pow_succ x (n+1),inv_mul_cancel_left,pow_one])
    rwa [pow_succ x n,mul_inv_rev, mul_assoc, inv_mul_cancel,mul_one] at e₂

omit [Fintype I] in
theorem hull_le_cone (S : Set (I → ℂ)) : hull S ⊆ cone S :=
  hull_mono fun x hx => ⟨1,x,hx,one_smul ℂ x⟩

variable {D E J : Type} [Fintype D] [Fintype E] [Fintype J]

theorem right_cone {S : Set (D × E → ℂ)} {T : Set (D × J → ℂ)}
    {A : Matrix D E ℂ} (B : Matrix E J ℂ)
    (h : ∀ C : Matrix D E ℂ, tab C ∈ S → tab (C * B) ∈ cone T) (ha : tab A ∈ cone S) :
    tab (A * B) ∈ cone T := by
  apply cone_substitution (f := fun v : D × E → ℂ => tab (mat v * B)) _ _ _ ha
  · intro x
    simp only [tab,Matrix.mul_apply,mat,Matrix.of_apply]
    exact Regular.sum fun i => (Regular.var _).mul (Regular.const _)
  · intro v _ a
    refine ⟨a,?_⟩
    change tab ((a • mat v) * B) = _
    rw [Matrix.smul_mul]
    rfl
  · exact fun v hv => h (mat v) hv

theorem left_cone {S : Set (E × J → ℂ)} {T : Set (D × J → ℂ)}
    (A : Matrix D E ℂ) {B : Matrix E J ℂ}
    (h : ∀ C : Matrix E J ℂ, tab C ∈ S → tab (A * C) ∈ cone T) (hb : tab B ∈ cone S) :
    tab (A * B) ∈ cone T := by
  apply cone_substitution (f := fun v : E × J → ℂ => tab (A * mat v)) _ _ _ hb
  · intro x
    simp only [tab,Matrix.mul_apply,mat,Matrix.of_apply]
    exact Regular.sum fun i => (Regular.const _).mul (Regular.var _)
  · intro v _ a
    refine ⟨a,?_⟩
    change tab (A * (a • mat v)) = _
    rw [Matrix.mul_smul]
    rfl
  · exact fun v hv => h (mat v) hv

omit [Fintype D] [Fintype E] in
theorem tab_inj {A B : Matrix D E ℂ} (e : tab A = tab B) : A = B := congrArg mat e

variable [DecidableEq D] (R : G →* Matrix D D ℂ)

theorem point_mul_cone {S T U : Set G} {a b : G}
    (ha : point R a ∈ cone (point R '' S)) (hb : point R b ∈ cone (point R '' T))
    (h : ∀ x ∈ S, ∀ y ∈ T, x*y ∈ U) :
    point R (a*b) ∈ cone (point R '' U) := by
  rw [point,map_mul]
  apply right_cone (R b) _ ha
  rintro A ⟨x,hx,hA⟩
  apply left_cone A _ hb
  rintro B ⟨y,hy,hB⟩
  exact subset_cone _ ⟨x*y,h _ hx _ hy,by rw [point,map_mul,tab_inj hA,tab_inj hB]⟩

end Holant.Interpolation
