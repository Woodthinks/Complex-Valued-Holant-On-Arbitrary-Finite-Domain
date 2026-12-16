import Holant.CookTrace

/-!
# Sector assignment on many directed circuits

An equivalence numbers each port by its vertex and its position on a
directed cycle at that vertex. The contraction separates into independent
traces. This permits an arbitrary scalar interaction among the ports.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Sector
open Channel Channel.Mixing
open scoped Classical

variable {S V D I : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
variable [Fintype D] [DecidableEq D] [Fintype I]
variable {P : I → Op D} {W : Matrix I I ℝ} {n : ℕ}

def split (f : S ≃ V × Fin n) (D : Type) : (V → Fin n → D) ≃ (S → D) where
  toFun x i := x (f i).1 (f i).2
  invFun x v k := x (f.symm (v,k))
  left_inv x := by funext v k; simp
  right_inv x := by funext i; simp

def evaluate (P : I → Op D) (σ : Equiv.Perm S) (p : S → I) :=
  ∑ x : S → D, ∏ i, P (p i) (x i) (x (σ i))

variable (h : Family P W) (σ : Equiv.Perm S) (f : S ≃ V × Fin n)
variable (z : V → Fin n) (e : ∀ i, f (σ i) = ((f i).1,finRotate n (f i).2))
include h z e

theorem factors (p : S → I) :
    evaluate P σ p =
      ∏ v, if ∀ i, p (f.symm (v,i)) = p (f.symm (v,z v))
           then (size (P (p (f.symm (v,z v)))) : ℂ) else 0 := by
  let u := fun (v : V) (a : Fin n → D) =>
    ∏ i, P (p (f.symm (v,i))) (a i) (a (finRotate n i))
  calc
    _ = ∑ x : V → Fin n → D, ∏ v, u v (x v) := by
      unfold evaluate
      rw [← (split f D).sum_comp]
      apply Finset.sum_congr rfl
      intro x _
      rw [← f.symm.prod_comp, Fintype.prod_prod_type]
      simp [split,e,u]
    _ = ∏ v, ∑ a : Fin n → D, u v a := (Fintype.prod_sum _).symm
    _ = _ := Finset.prod_congr rfl (fun v _ =>
      cycle h (fun i => p (f.symm (v,i))) (z v))

theorem weighted (q : (S → I) → ℂ) :
    (∑ p, q p * evaluate P σ p) =
      ∑ a : V → I, q (fun i => a (f i).1) * ∏ v, (size (P (a v)) : ℂ) := by
  let lift := fun (a : V → I) (i : S) => a (f i).1
  have inj : Function.Injective lift := by
    intro a b eq
    funext v
    simpa [lift] using congrFun eq (f.symm (v,z v))
  symm
  refine Fintype.sum_of_injective lift inj _ _ ?_ ?_
  · intro p hp
    have bad : ¬ ∀ v i, p (f.symm (v,i)) = p (f.symm (v,z v)) := by
      intro good
      refine hp ⟨fun v => p (f.symm (v,z v)),?_⟩
      funext j
      simpa [lift] using (good (f j).1 (f j).2).symm
    obtain ⟨v,hv⟩ := not_forall.mp bad
    rw [factors h σ f z e p, Finset.prod_eq_zero (Finset.mem_univ v)
      (ite_eq_right hv),mul_zero]
  · intro a
    rw [factors h σ f z e]
    simp [lift]

end Holant.Cook.Sector
