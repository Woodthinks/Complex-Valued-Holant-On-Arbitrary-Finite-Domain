import Framework.BundleForward

/-! On an ordinary graph an observable scalar on the wire contributes exactly one scalar per edge, also for loops and repeated labels. This applies to every rectangular change of state space. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Bond
open Matrix Structure Spaces Observed Systems

variable {D L V E : Type} [Fintype D] [DecidableEq D] [Fintype V] [Fintype E] [DecidableEq E]
variable {F : Alphabet D} (G : Wiring F.arity V E Empty)

omit [Fintype E] [DecidableEq E] in
theorem off_edges : weight G F.entry ∈ on F (E × Bool) := by
  have h := Spaces.diagram (inputDiagram F G.label (ports G))
  rw [inputDiagram_eval] at h
  exact h

omit [DecidableEq D] in
theorem uniform_test (M : Matrix D D ℂ) :
    test (repeatOn E (toTable M)) (weight G F.entry)=
      value (weight G F.entry) (fun _ => M) := by
  rw [swap]; rfl

theorem observed_scale {M : Matrix D D ℂ} {c : ℂ}
    (h : toTable M ∈ on F _) (s : Seen F (toTable M) (c • toTable 1)) :
    value (weight G F.entry) (fun _ => M)=c^Fintype.card E * G.eval F.entry Empty.elim := by
  obtain ⟨A,t⟩ := Systems.wire F
  have u : toTable (1 : Matrix D D ℂ) ∈ on F Bool := t ▸ Spaces.diagram A
  have v := replicate F _ _ E h ((on F _).smul_mem c u) s
  rw [← uniform_test,v _ (off_edges G),as_bonds]
  change test (repeatOn E (toTable (c • 1))) (weight G F.entry)=_
  rw [uniform_test]
  simp only [value,Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable [Fintype L]

theorem observable (U : Matrix D L ℂ) {c : ℂ}
    (h : toTable (U*Uᵀ) ∈ on F _) (s : Seen F (toTable (U*Uᵀ)) (c • toTable 1)) :
    G.eval (change F.entry U) Empty.elim=c^Fintype.card E * G.eval F.entry Empty.elim := by
  rw [transfer,observed_scale G h s]

end Holant.Framework.Bond
