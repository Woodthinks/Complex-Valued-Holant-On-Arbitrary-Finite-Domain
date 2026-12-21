import Framework.SignAlphabet

/-! Both ends of a self-loop on a listed vertex have the same sign. Their cap pairing is zero, even with other inputs and an arbitrary open boundary. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.SignLayer


variable {D R Q : Type} [Fintype D] [Fintype R] [Fintype Q] [DecidableEq D] [DecidableEq R]
variable (e : Index D R ≃ Q) (F : Alphabet D) [DecidableEq Q]

theorem same_sign (i : (alphabet e F).Label)
    (h : i≠none) (x : Fin ((alphabet e F).degree i) → Index D R)
    (t : (basis e).read x ((alphabet e F).table i)≠0) (a b) : x b ≠ flip (x a) := by
  cases i with
  | none => exact (h rfl).elim
  | some j =>
    obtain ⟨s,w,_,rfl⟩ := supported e (F.entry j) t
    cases s <;> simp [code,flip]

theorem self_loop {B : Type} [Fintype B] (G : Diagram (alphabet e F) B)
    (v : Fin G.vertices) (h : G.graph.label v≠none)
    (a b : Fin ((alphabet e F).degree (G.graph.label v))) (u : Fin G.edges)
    (l : G.graph.pin ⟨v,a⟩=.inl (u,false)) (r : G.graph.pin ⟨v,b⟩=.inl (u,true)) :
    G.eval=0 := by
  unfold Diagram.eval
  rw [(basis e).summands]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases k : (basis e).gates G.graph (alphabet e F).table x*(basis e).gains G.graph x=0
  · rw [k,zero_smul]
  have z := (basis e).rule _ _ |>.mp
    ((Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul k)) u (Finset.mem_univ _))
  have y := (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul k)) v (Finset.mem_univ _)
  simp only [Letters.endAt,Letters.pin,← r,← l,Equiv.symm_apply_apply] at z
  exact (same_sign e F _ h (x v) y a b z).elim

end Holant.Framework.SignLayer
