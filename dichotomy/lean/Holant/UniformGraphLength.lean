import Holant.MachineBounds
import Holant.Size
import Holant.UniformShape

/-! The incidence encoding has quadratic length in the number of
vertices and edges. Under a degree bound the vertex count alone
controls this length, including for empty graphs. -/

set_option autoImplicit false
namespace Holant.Oracle.Modular.UniformResidue

variable {D : Type} {F : Alphabet D} {X : Type}

theorem input_poly (G : X → Instance F) :
    PolyCost (fun x => (G x).vertices + (G x).edges)
      (fun x => (Encoding.input (G x)).length) :=
  ⟨⟨2 * F.count + 5,2⟩,fun x => Encoding.input_le (G x)⟩

theorem size_le_vertices (G : Instance F) {k : ℕ}
    (h : ∀ v, F.degree (G.graph.label v) ≤ k) :
    G.vertices + G.edges ≤ (k + 1) * G.vertices := by
  have bound : (∑ v, F.degree (G.graph.label v)) ≤ k * G.vertices := by
    calc
      _ ≤ ∑ _ : Fin G.vertices, k := Finset.sum_le_sum fun v _ => h v
      _ = _ := by simp [Nat.mul_comm]
  rw [G.graph.handshake] at bound
  simp only [Fintype.card_fin,Fintype.card_empty,Nat.add_zero] at bound
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem input_vertices_poly (G : X → Instance F) {k : ℕ}
    (h : ∀ x v, F.degree ((G x).graph.label v) ≤ k) :
    PolyCost (fun x => (G x).vertices) (fun x => (Encoding.input (G x)).length) := by
  let n := fun x => (G x).vertices
  exact (((PolyCost.const n (k+1)).mul (.identity n)).smaller
    (fun x => size_le_vertices (G x) (h x))).trans (input_poly G)

/-- The equality label has degree two even when the other labels have
degree at most one. -/
theorem shape_size_le {k : ℕ} (G : Instance (shape D k)) :
    G.vertices + G.edges ≤ (max k 2 + 1) * G.vertices :=
  size_le_vertices G (fun _ => degree_le D k _)

theorem shape_input_poly {k : ℕ} (G : X → Instance (shape D k)) :
    PolyCost (fun x => (G x).vertices) (fun x => (Encoding.input (G x)).length) :=
  input_vertices_poly G (fun _ _ => degree_le D k _)

end Holant.Oracle.Modular.UniformResidue
