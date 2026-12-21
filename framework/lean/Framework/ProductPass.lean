import Framework.ProductTest

/-! Tensor products preserve the directed criterion. Balanced representatives can be taken separately by comparing their cover values. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Bundled
open _root_.Holant.Directed

variable {D L : Type} [Fintype D] [Fintype L] (T : Four D) (R : Four L)

theorem covers (c : Cover) : c.value (join T R)=c.value T*c.value R := by
  let u := Equiv.arrowProdEquivProdArrow (Fin c.n) (fun _ => D) (fun _ => L)
  rw [Cover.value,Cover.value,Cover.value,Finset.sum_mul_sum]
  conv_rhs => rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv u _ _ fun x => ?_
  conv_rhs => rw [Finset.sum_mul_sum,← Fintype.sum_prod_type']
  refine Fintype.sum_equiv u _ _ fun y => ?_
  simp only [arguments,Finset.prod_mul_distrib]
  rfl

variable [DecidableEq D] [DecidableEq L]

theorem passes (p : PassesBase T) (q : PassesBase R) :
    PassesBase (join T R) := by
  obtain ⟨U,u,b,_,k⟩ := Gauge.balanced_exists T
  obtain ⟨V,v,a,_,m⟩ := Gauge.balanced_exists R
  have z (c : Cover) : c.value (join U V)=c.value (join T R) := by
    rw [covers,covers,k,m]
  rw [← Invariant.passes_of_values z,passes_iff_at (Gauge.mem_closure _) (balance U V b a)]
  by_cases l : U=0
  · exact .inl (by funext x; simp [join,l])
  by_cases r : V=0
  · exact .inl (by funext x; simp [join,r])
  exact .inr (ordinary U V (p U u b l) (q V v a r))

end Holant.Framework.Bundled
