import Framework.SignatureReplacement

/-! A fixed family of single-vertex simulations handles all instances, even when labels are repeated and ports of one vertex are joined to each other. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Substitution
open Structure

variable {D L : Type} [Fintype D] [Fintype L] [DecidableEq D] [DecidableEq L]
variable (F : Alphabet D) (K : Alphabet L) (e : D ↪ L)

def Simulates : Prop :=
  ∀ i : F.Label, ∃ T : Diagram K (Fin (F.degree i)),
    T.eval=Bond.change F.table (States.inclusion e) i

theorem linear (h : Simulates F K e) :
    ∃ M : ℕ, ∀ G : Instance F, ∃ H : Instance K, H.size ≤ M*G.size ∧
      Holant.partition H=Holant.partition G := by
  choose T k using h
  let b := Finset.univ.sup (fun i => (T i).size)
  refine ⟨b+1,fun G => ⟨replace G.graph T,?_,simulate G.graph T F.table e k⟩⟩
  rw [replacement_size,Fintype.card_fin]
  have u : (∑ v, (T (G.graph.label v)).size) ≤ ∑ _ : Fin G.vertices, b :=
    Finset.sum_le_sum (fun v _ => Finset.le_sup (f := fun i => (T i).size) (Finset.mem_univ _))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at u
  unfold Diagram.size at *
  rw [mul_add,add_mul,add_mul,mul_comm b G.vertices,one_mul,one_mul]
  omega

omit [DecidableEq D] in
theorem realizes {k : ℕ} {f : Tensor D k} (g : Diagram K (Fin k))
    (h : ∀ x, g.eval (e ∘ x)=f x)
    (a : ∀ y, g.eval y≠0 → ∀ j, y j ∈ Set.range e) :
    g.eval=Bond.change (r := fun _ : Unit => k) (fun _ => f) (States.inclusion e) () := by
  funext y
  by_cases t : ∀ j, y j ∈ Set.range e
  · choose z hz using t
    have b : y=e ∘ z := (funext hz).symm
    rw [b,h,States.on_image]
  rw [States.off_image _ _ _ _ (not_forall.mp t)]
  exact Classical.byContradiction fun d => t (a y d)

end Holant.Framework.Substitution
