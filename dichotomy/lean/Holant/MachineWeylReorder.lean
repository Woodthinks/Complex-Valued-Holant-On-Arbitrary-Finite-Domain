import Holant.MachineWeylReindex

/-!
# Local tests under renaming

A projector at a numbered slot may be zero or may correspond to a
physical projector. An all-zero member only introduces the zero tensor.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Weyl
open Matrix Quadratic
variable {I J k : Type} [Field k] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {D L : I → Type} {A B : J → Type} [∀ i, Fintype (D i)] [∀ j, Fintype (A j)]
  (p : J ≃ I) (u : ∀ j, D (p j) ≃ A j)
  {Q : ∀ i, L i → Matrix (D i × D i) (D i × D i) k}
  {P : ∀ j, B j → Matrix (A j × A j) (A j × A j) k}
  {x y : (∀ i, D i) → k}

theorem ProductTest.reorder (h : ProductTest Q x y)
    (fit : ∀ j M, (∃ b, P j b *ᵥ flat M = flat M) →
      ∃ l, Q (p j) l *ᵥ flat (M.submatrix (u j) (u j)) =
        flat (M.submatrix (u j) (u j))) :
    ProductTest P (x ∘ (positions p u).symm) (y ∘ (positions p u).symm) := by
  intro M hm
  apply reindexed_follows
  rw [kron_reindex]
  apply h
  intro i
  obtain ⟨j,rfl⟩ := p.surjective i
  simp only [Equiv.piCongrLeft_apply_apply]
  exact fit j (M j) (hm j)

theorem ProductTest.pad (h : ProductTest Q x y)
    (fit : ∀ j b, P j b = 0 ∨ ∃ l,
      Q (p j) l = (P j b).submatrix ((u j).prodCongr (u j)) ((u j).prodCongr (u j))) :
    ProductTest P (x ∘ (positions p u).symm) (y ∘ (positions p u).symm) := by
  classical
  intro M hm
  choose b hb using hm
  by_cases z : ∃ j, P j (b j) = 0
  · obtain ⟨j,hj⟩ := z
    have v := hb j
    rw [hj,Matrix.zero_mulVec] at v
    have t : kron M = 0 := by
      ext a c
      rw [kron,Matrix.of_apply,Matrix.zero_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (congrFun v.symm (a j,c j))
    rw [t]
    simp [Follows]
  push Not at z
  apply reindexed_follows
  rw [kron_reindex]
  apply h
  intro i
  obtain ⟨j,rfl⟩ := p.surjective i
  obtain ⟨l,hj⟩ := (fit j (b j)).resolve_left (z j)
  refine ⟨l,?_⟩
  rw [hj,Equiv.piCongrLeft_apply_apply]
  exact reindexed_line (u j) (hb j)

end Holant.Oracle.Chart.Weyl
