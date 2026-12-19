import Holant.MachineScanPad

/-! Entrywise tests commute with arbitrary embeddings of the
computing extension. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Oracle.Chart.Images
open Matrix Channel Pauli Conditional Descent Transfer
open scoped MatrixOrder ComplexOrder Kronecker Classical

variable {A B I J K : Type} [Fintype A] [Fintype B] [Field K]
  {F : J → Matrix A B K} {P : Matrix A A K} {Q : J → Matrix A A K} {S : I → Matrix A A K}


variable [DecidableEq A] {L : Type} [Field L] (θ : K →+* L)

theorem matrix_inj {X Y : Type} {D E : Matrix X Y K} :
    D.map θ = E.map θ ↔ D = E :=
  ⟨fun e => Matrix.ext fun i j => θ.injective (congrArg (fun M : Matrix X Y L => M i j) e),
    fun e => by rw [e]⟩

theorem base_change (D : Matrix (A × A) (A × A) K) :
    Certified (P.map θ) (fun j => (Q j).map θ) (D.map θ) ↔ Certified P Q D := by
  have a (U : Matrix A A K) :
      (U.map θ ⊗ₖ (1 : Matrix A A L)) * D.map θ =
        ((U ⊗ₖ (1 : Matrix A A K)) * D).map θ := by
    rw [Matrix.map_mul,pair_map,Matrix.map_one _ (map_zero _) (map_one _)]
  simp only [Certified,a,← pair_map,matrix_inj]

variable {X : Type} [Fintype X] {Ω : Type} [Field Ω] {m : ℕ}

omit [DecidableEq A] in
theorem lift_table {T : J → Matrix X X Ω} {M : Fin m → Matrix X X K}
    (w : X ≃ A × B) (f : X → K) (θ : K →+* Ω)
    (e : Cut.Used M ≃ J) (t : ∀ i, θ.mapMatrix (M i.val) = T (e i))
    {C : Matrix A A Ω} {U : J → Matrix A A Ω} {R : I → Matrix A A Ω}
    (a : Scan (fun j => flat w (T j *ᵥ (θ ∘ f))) C U) (r : Enumerates U R) :
    ∃ U', Scan (fun j => (flat w (M j *ᵥ f)).map θ) C U' ∧ Enumerates U' R := by
  let U' := fun j => if h : M j = 0 then (0 : Matrix A A Ω) else U (e ⟨j,h⟩)
  refine ⟨U',a.inflate r (fun j => ?_) (fun i => ?_)⟩
  · rw [project_map]
    by_cases h : M j = 0
    · exact .inl ⟨by ext; simp [h,flat],dite_eq_left h⟩
    have b : (M j).map θ = T (e ⟨j,h⟩) := t ⟨j,h⟩
    exact .inr ⟨e ⟨j,h⟩,by rw [b],dite_eq_right h⟩
  obtain ⟨⟨j,h⟩,rfl⟩ := e.surjective i
  exact ⟨j,dite_eq_right h⟩

end Holant.Oracle.Chart.Images
