import Holant.ScalarFiber

/-! The single-label cut gives a common rank-one identity on each
nonempty column. The exponent uses only the number of ambient tuples. -/
set_option autoImplicit false
noncomputable section
namespace Holant.ClassicalSum
open Finset Transitions
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq
namespace Scalar
variable {σ I : Type} {D : σ → Type} [∀ t, Fintype (D t)]
    [Fintype I] [DecidableEq I] {s : I → σ} {T : Family D}
    {f g : Tuple D s → ℂ}


variable (i : I)

def Same (i : I) (x y : Tuple D s) := ∀ j, j ≠ i → x j = y j

def FlatRows (i : I) (f : Tuple D s → ℂ) : Prop :=
  ∀ x y, f x ≠ 0 → f y ≠ 0 → Same i x y → ∀ z,
    f x * f (loc i (y i) z) = f y * f (loc i (x i) z)

omit [Fintype I] [∀ t,Fintype (D t)] in
theorem Same.loc_eq {x y : Tuple D s} (h : Same i x y) : loc i (x i) y = x := by
  funext j
  by_cases hj : j = i
  · subst j; simp [loc]
  simp [loc,hj,h j hj]

theorem flat_rows (hf : T.has s f) :
    FlatRows i (fun x => f x ^ (Fintype.card (Tuple D s)).factorial) := by
  intro x y hx hy he z
  have hn : (Fintype.card (Tuple D s)).factorial ≠ 0 := Nat.factorial_pos _ |>.ne'
  have h1 : f x ≠ 0 := fun e => hx (by simp only [e,zero_pow hn])
  have h2 : f y ≠ 0 := fun e => hy (by simp only [e,zero_pow hn])
  have h3 := T.splice_powered hf ({i} : Set I)
  obtain ⟨m,hm,hb,hh⟩ := powered_rows h3 (x := x) (y := y) ⟨y,by
    simpa only [at_loc,he.loc_eq i,same_loc] using And.intro h1 h2⟩
  have ht := hh y z
  simp only [at_loc,he.loc_eq i,same_loc] at ht
  obtain ⟨l,hl⟩ := Nat.dvd_factorial hm hb
  rw [← mul_pow,← mul_pow,hl,pow_mul,pow_mul,ht]

omit [Fintype I] [∀ t,Fintype (D t)] in
theorem FlatRows.power (h : FlatRows i f) {k : ℕ} (hk : 0 < k) :
    FlatRows i (fun x => f x ^ k) := by
  intro x y hx hy he z
  have h1 : f x ≠ 0 := fun e => hx (by simp only [e,zero_pow hk.ne'])
  have h2 : f y ≠ 0 := fun e => hy (by simp only [e,zero_pow hk.ne'])
  rw [← mul_pow,← mul_pow,h x y h1 h2 he z]

theorem FlatRows.ratio (h : FlatRows i f)
    {x y : Tuple D s} (hx : f x ≠ 0) (hy : f y ≠ 0) (he : Same i x y) :
    f x * row i f y = f y * row i f x := by
  rw [row,row,mul_sum,mul_sum]
  apply sum_bij (fun z _ => loc i (x i) z)
  · intro z _
    simp [loc]
  · intro z hz u hu e
    have hz' := (mem_filter.mp hz).2
    have hu' := (mem_filter.mp hu).2
    funext j
    by_cases hj : j = i
    · subst j; exact hz'.trans hu'.symm
    simpa [loc,hj] using congrFun e j
  · intro z hz
    refine ⟨loc i (y i) z,by simp [loc],?_⟩
    simp [loc,← (mem_filter.mp hz).2]
  intro z hz
  simpa only [← (mem_filter.mp hz).2,same_loc] using h x y hx hy he z

end Scalar
end Holant.ClassicalSum
