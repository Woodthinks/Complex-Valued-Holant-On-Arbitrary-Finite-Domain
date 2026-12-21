import Framework.FixedPadding

/-! Fixed arity language with uniform vanishing tests and a conjugation symmetry. The two-dimensional sign factor forces indecomposability of every nonzero entry. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.FixedLift
open Structure SignLayer

open scoped ComplexConjugate
variable {D R Q : Type} [Fintype D] [Fintype Q] [Fintype R]
variable [DecidableEq D] [DecidableEq Q] [DecidableEq R]
variable (F : Alphabet D) (r : ℕ) (e : Index (Option D) R ≃ Q)

def RealMenu {D : Type} (F : Alphabet D) := ∀ i x, conj (F.entry i x)=F.entry i x

structure Protected (K : Alphabet Q) : Prop where
  arity : ∀ i, K.arity i=r
  indivisible : ∀ i, Indecomposable (K.entry i)
  unary : ∀ {B : Type} [Fintype B] [Unique B] (G : Diagram K B), G.eval=0
  loop : ∀ {B : Type} [Fintype B] (G : Diagram K B)
    (v : Fin G.vertices), G.graph.label v≠none →
    ∀ (a b : Fin (K.degree (G.graph.label v))) (u : Fin G.edges),
    G.graph.pin ⟨v,a⟩=.inl (u,false) → G.graph.pin ⟨v,b⟩=.inl (u,true) → G.eval=0

theorem guard [Nonempty D] (k : small F r) (h : ∀ i, F.entry i≠0) :
    Protected r (result F r e) := by
  have len (i) : (Filling.menu F (deficit F r)).arity i=r := exact_length _ _ k _
  refine ⟨len,fun i => input e _ i ?_ (Filling.menu_nonzero F _ h i),?_,?_⟩
  · exact (Nat.lt_of_lt_of_le (by decide : 0<2) k.1).trans_le (len i).ge
  · intro B _ _ G
    exact no_unary e _ r k.1 (fun i => (len i).symm ▸ dvd_refl r) G
  intro B _ G
  exact self_loop e _ G

omit [DecidableEq Q] in
theorem real (h : RealMenu F) : RealMenu (result F r e) :=
  Filling.preserves_real F _ e h

end Holant.Framework.FixedLift
