import Framework.SignLift

/-! The sign layer forces indecomposability on every nontrivial cut. One nonzero data word supplies the two diagonal entries of every witnessing minor. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.SignLayer
open Structure

variable {D R Q : Type} [Fintype D] [Fintype R] [Fintype Q] [DecidableEq D] [DecidableEq R]
variable (e : Index D R ≃ Q) {n : ℕ} (f : Tensor D n)

theorem crossed (s : Finset (Fin n)) (a : 0<s.card) (b : s.card<n) (x : Fin n → D) :
    (basis e).read (mix s (code R false x) (code R true x)) (lift e f)=0 := by
  obtain ⟨i,k⟩ := Finset.card_pos.mp a
  obtain ⟨j,_,w⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show s.card < (Finset.univ : Finset (Fin n)).card by simpa using b)
  by_contra t
  obtain ⟨u,y,_,h⟩ := supported e f t
  have c := congrFun h i
  have d := congrFun h j
  cases u <;> simp [mix,code,k,w] at c d

theorem indecomposable (hn : 0<n) (t : f≠0) : Indecomposable (lift e f) := by
  obtain ⟨x,k⟩ := Function.ne_iff.mp t
  change f x≠0 at k
  apply (basis e).indecomposable_of_transform
  constructor
  · intro h
    exact k ((recover e f hn true x).symm.trans (congrFun h _))
  intro s a b u
  have m := (splits_iff_minors _ _).mp u (code R false x) (code R true x)
  unfold Letters.transform at m
  rw [recover e f hn,recover e f hn,crossed e f s a b,zero_mul] at m
  exact mul_ne_zero k k m

end Holant.Framework.SignLayer
