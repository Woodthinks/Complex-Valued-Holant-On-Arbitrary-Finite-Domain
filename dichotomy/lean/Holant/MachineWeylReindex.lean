import Holant.MachineWiringOrder

/-!
# Reordering local eigenline tests

The two permutations act at different levels. One renames a slot's
alphabet and the other renumbers the slots of a vertex. The lifted
permutation preserves the local pairing and expectation exactly.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Weyl
open Matrix Quadratic
variable {X Y I J k : Type} [Field k] [Fintype X] [Fintype Y]
  (e : X ≃ Y)

theorem reindexed_dot (x y : X → k) :
    (y ∘ e.symm) ⬝ᵥ (x ∘ e.symm) = y ⬝ᵥ x :=
  e.symm.sum_comp (fun i => y i * x i)

theorem reindexed_action (M : Matrix Y Y k) (x : X → k) :
    (M *ᵥ (x ∘ e.symm)) ∘ e = M.submatrix e e *ᵥ x := by
  funext i
  symm
  exact Fintype.sum_equiv e _ _ (fun a => by simp)

theorem reindexed_expect (M : Matrix Y Y k) (x y : X → k) :
    (y ∘ e.symm) ⬝ᵥ (M *ᵥ (x ∘ e.symm)) = y ⬝ᵥ (M.submatrix e e *ᵥ x) := by
  rw [← reindexed_action]
  symm
  exact Fintype.sum_equiv e _ _ (fun a => by simp)

theorem reindexed_follows {M : Matrix Y Y k} {x y : X → k}
    (h : Follows x y (M.submatrix e e)) :
    Follows (x ∘ e.symm) (y ∘ e.symm) M := by
  intro nz
  rw [reindexed_expect] at nz ⊢
  funext j
  obtain ⟨i,rfl⟩ := e.surjective j
  have eq := congrFun ((reindexed_action e M x).trans (h nz)) i
  simpa only [Function.comp_apply,Pi.smul_apply,Equiv.symm_apply_apply] using eq

theorem reindexed_line {Q : Matrix (Y × Y) (Y × Y) k} {M : Matrix Y Y k}
    (h : Q *ᵥ flat M = flat M) :
    Q.submatrix (e.prodCongr e) (e.prodCongr e) *ᵥ flat (M.submatrix e e) =
      flat (M.submatrix e e) := by
  funext i
  refine Eq.trans ?_ (congrFun h (e.prodCongr e i))
  exact Fintype.sum_equiv (e.prodCongr e) _ _ (fun _ => rfl)

variable {D : I → Type} {A : J → Type}
  (p : J ≃ I) (u : ∀ j, D (p j) ≃ A j)

def positions : (∀ i, D i) ≃ (∀ j, A j) :=
  (Equiv.piCongrLeft D p).symm.trans (Equiv.piCongrRight u)

variable [Fintype I] [Fintype J]

theorem kron_reindex (M : ∀ j, Matrix (A j) (A j) k) :
    (kron M).submatrix (positions p u) (positions p u) =
      kron ((Equiv.piCongrLeft (fun i => Matrix (D i) (D i) k) p)
        (fun j => (M j).submatrix (u j) (u j))) := by
  let T := (Equiv.piCongrLeft (fun i => Matrix (D i) (D i) k) p)
    (fun j => (M j).submatrix (u j) (u j))
  ext x y
  change (∏ j, M j (u j (x (p j))) (u j (y (p j)))) = ∏ i, T i (x i) (y i)
  apply Fintype.prod_equiv p
  intro j
  simp [T]

end Holant.Oracle.Chart.Weyl
