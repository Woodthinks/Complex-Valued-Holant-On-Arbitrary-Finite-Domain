import Framework.FieldLanguage
import Framework.Arity

/-! In characteristic two the affine cube has no unintended binary
directions even when every Pauli binary is available. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace Holant.Framework
open Matrix Structure Ports BinaryFactors

theorem input_binary {D : Type} [Fintype D] [DecidableEq D] (F : Alphabet D)
    (i : Fin F.count) (M : Matrix D D ℂ) (e : Fin (F.arity i) ≃ Bool)
    (h : ∀ x : Bool → D, F.entry i (x ∘ e) = M (x false) (x true)) :
    M ∈ ordinary F := by
  refine ⟨inputDiagram F (fun _ : Unit => i) ((singleOrder F i).trans e),?_⟩
  ext u v
  rw [bend,Matrix.of_apply,inputDiagram_eval]
  simp only [Fintype.prod_unique]
  exact h (fun j : Bool => if j then v else u)

namespace BinaryCode
variable {D : Type} [Field D] [Fintype D] [DecidableEq D] [CharP D 2] (ψ : AddChar D ℂ)

theorem supplied (a b : D) : Weyl.W ψ a b ∈ ordinary (field ψ) := by
  let e := Fintype.equivFin (Tag D)
  let i := e (some (a,b))
  obtain ⟨σ,t⟩ : ∃ σ : Fin (ar (e.symm i)) ≃ Bool,
      ∀ x : Bool → D, lab ψ (e.symm i) (x ∘ σ) = Weyl.W ψ a b (x false) (x true) := by
    rw [show e.symm i=some (a,b) from e.symm_apply_apply _]
    exact ⟨finTwoEquiv, fun _ => rfl⟩
  exact input_binary (field ψ) i _ σ t

theorem exact_directions (M : Matrix D D ℂ) (m : M ∈ ordinary (field ψ)) (n : M ≠ 0) :
    ∃ a b : D, ∃ c : ℂ, c ≠ 0 ∧ M=c • Weyl.W ψ a b := by
  obtain ⟨G,rfl⟩ := m
  have k : G.eval ≠ 0 := by
    intro z
    apply n
    ext u v
    rw [bend,Matrix.of_apply,z]
    rfl
  have d := dual_boundary G.graph _ (locals_dual ψ)
  have l := closed G.graph _ _ (local_law ψ)
  obtain ⟨a,b,c,p,t⟩ := l.binary d k
  exact ⟨a,b,c,p,Matrix.ext (fun u v => t u v)⟩

theorem paired {n : ℕ} (g : Diagram (field ψ) (Fin n)) (h : Even n) (b : n<8) :
    Pairing g.eval := by
  have z : Fintype.card (Fin n) ≤ 6 := by
    rw [Fintype.card_fin]
    obtain ⟨_,_⟩ := h
    omega
  exact (pairing h).mpr ((closed g.graph _ _ (local_law ψ)).small
    (dual_boundary g.graph _ (locals_dual ψ)) z)

theorem large_input :
    ∃ i : Fin (field ψ).count, (field ψ).arity i=8 ∧ Indecomposable ((field ψ).entry i) := by
  let e := Fintype.equivFin (Tag D)
  refine ⟨e none,?_⟩
  change ar (e.symm (e none))=8 ∧ Indecomposable (lab ψ (e.symm (e none)))
  rw [e.symm_apply_apply]
  exact ⟨rfl,cube_connected⟩

theorem field_first : First (field ψ) (some 8) := by
  obtain ⟨i,b,p⟩ := large_input ψ
  have ev : Even ((field ψ).arity i) := by rw [b];exact ⟨4,rfl⟩
  have no : ¬Pairing ((field ψ).entry i) := fun h =>
    (factored_of_pairing h).not_indecomposable (by omega) p
  obtain ⟨k,t,l⟩ := least_le_input (field ψ) i ev p.1 no
  have a : 8≤k := by
    by_contra! q
    obtain ⟨_,r,G,_,v⟩ := t.1
    exact v (paired ψ G r q)
  rw [b] at l
  exact le_antisymm a l ▸ (show First (field ψ) (some k) from t)

end BinaryCode
end Holant.Framework
