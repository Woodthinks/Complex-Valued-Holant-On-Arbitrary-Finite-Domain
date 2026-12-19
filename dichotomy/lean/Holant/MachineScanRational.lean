import Holant.MachineScanSymmetry
import Holant.MachineScanFlatten

/-! A new copy gate stays in the ground field under branch refinement.
Individual labels may lie in a finite extension. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Oracle.Chart.Images
open Matrix Channel Pauli Conditional Descent Transfer
open scoped MatrixOrder ComplexOrder Kronecker Classical

variable {A B I J K : Type} [Fintype A] [Fintype B] [Field K]
  {F : J → Matrix A B K} {P : Matrix A A K} {Q : J → Matrix A A K} {S : I → Matrix A A K}


section
variable {Ω Y : Type} [Field Ω] [Fintype K] [Algebra K Ω]

omit [Fintype A] in
theorem fixed {M : Matrix A Y Ω} (h : M.map (System.frob K Ω) = M) :
    ∃ L : Matrix A Y K, L.map (algebraMap K Ω) = M := by
  have t (i j) : ∃ z : K, algebraMap K Ω z = M i j := by
    rw [Extension.image_iff]
    exact congrArg (fun U : Matrix A Y Ω => U i j) h
  choose L l using t
  exact ⟨Matrix.of L,Matrix.ext l⟩

omit [Fintype A] in
theorem defined (M : Matrix A Y K) :
    (M.map (algebraMap K Ω)).map (System.frob K Ω) = M.map (algebraMap K Ω) :=
  Matrix.ext fun _ _ => (FiniteField.frobeniusAlgHom K Ω).commutes _

variable [Fintype Y] [DecidableEq Y] [Fintype I] [Fintype J]

omit [Fintype A] [Fintype B] in
theorem reindex (w : Y ≃ A × B) {T : J → Matrix Y Y Ω} {M : Matrix (Y × Y) (Y × Y) K}
    (f : Y → K) (h : Cut T) (e : M.map (algebraMap K Ω) = Cut.copy T) :
    ∃ σ : Equiv.Perm J, ∀ j,
      (flat w (T j *ᵥ (algebraMap K Ω ∘ f))).map (System.frob K Ω) =
      flat w (T (σ j) *ᵥ (algebraMap K Ω ∘ f)) := by
  let u := System.frob K Ω
  have r : Cut.copy (fun i => u.mapMatrix (T i)) = Cut.copy T := by
    rw [← Cut.copy_map,← e]
    exact defined M
  obtain ⟨σ,z⟩ := Cut.unique (Cut.mapped u h) h r
  refine ⟨σ,fun i => ?_⟩
  have a : u ∘ (algebraMap K Ω ∘ f) = algebraMap K Ω ∘ f :=
    funext fun _ => (FiniteField.frobeniusAlgHom K Ω).commutes _
  have m : (T i).map u = T (σ i) := z i
  rw [project_map,m,a]

theorem rational (w : Y ≃ A × B) {T : J → Matrix Y Y Ω} {M : Matrix (Y × Y) (Y × Y) K}
    (f : Y → K) (h : Cut T) (e : M.map (algebraMap K Ω) = Cut.copy T)
    {Q : J → Matrix A A Ω} {S : I → Matrix A A Ω}
    (r : Scan (fun j => flat w (T j *ᵥ (algebraMap K Ω ∘ f))) (P.map (algebraMap K Ω)) Q)
    (g : Enumerates Q S) :
    ∃ N : Matrix (A × A) (A × A) K, N.map (algebraMap K Ω) = Cut.copy S := by
  obtain ⟨σ,l⟩ := reindex w f h e
  exact fixed (g.copy_fixed _ σ (r.permuted _ σ l (defined P)))

end
end Holant.Oracle.Chart.Images
