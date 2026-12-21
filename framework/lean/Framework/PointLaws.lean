import Framework.AlgebraicPoint

/-! The graph of the specialization is a partial function on complex coefficients. It fixes all algebraic numbers and is closed under every finite sum and product. -/
set_option autoImplicit false
set_option maxHeartbeats 1160000
noncomputable section
namespace Holant.Framework.AlgebraicPoint

variable (p : Place)
def Rel (x y : ℂ) := ∃ z : p.R, z.val=x ∧ p.apply z=y

theorem known {x : ℂ} (h : IsAlgebraic ℚ x) : Rel p x x := by
  let y : K := ⟨x,mem_algebraicClosure_iff.mpr h⟩
  exact ⟨algebraMap K p.R y,rfl,p.apply.commutes y⟩

theorem assign {x : ℂ} (h : x ∈ p.R) : ∃ y, Rel p x y :=
  ⟨_,⟨x,h⟩,rfl,rfl⟩

variable {p} {x y z v : ℂ}

theorem Rel.algebraic (t : Rel p x y) : IsAlgebraic ℚ y := by
  obtain ⟨w,_,rfl⟩ := t
  exact p.algebraic w

theorem Rel.single (h : Rel p x y) (k : Rel p x z) : y=z := by
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨w,t,rfl⟩ := k
  exact congrArg p.apply (Subtype.ext t.symm)

theorem Rel.mul (h : Rel p x y) (k : Rel p z v) : Rel p (x*z) (y*v) := by
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨w,rfl,rfl⟩ := k
  exact ⟨u*w,rfl,map_mul _ _ _⟩

theorem Rel.congr (h : Rel p x y) (k : Rel p z v) (e : x=z) : y=v := by
  subst z
  exact h.single k

variable {I : Type} [Fintype I] {a b : I → ℂ}
theorem Rel.sum (h : ∀ i, Rel p (a i) (b i)) : Rel p (∑ i, a i) (∑ i, b i) := by
  choose u w e using h
  refine ⟨∑ i, u i,?_,by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => e i⟩
  change p.R.val (∑ i, u i)=_
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => w i

theorem Rel.prod (h : ∀ i, Rel p (a i) (b i)) : Rel p (∏ i, a i) (∏ i, b i) := by
  choose u w e using h
  refine ⟨∏ i, u i,?_,by rw [map_prod]; exact Finset.prod_congr rfl fun i _ => e i⟩
  change p.R.val (∏ i, u i)=_
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => w i

end Holant.Framework.AlgebraicPoint
