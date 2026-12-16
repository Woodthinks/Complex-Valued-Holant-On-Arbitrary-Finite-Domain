import Holant.Bouquet
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Reading the cycles in the bouquet signature

After fixing the first assignment, every off-diagonal second assignment
gives a zero factor. Taking η = β ∘ π leaves precisely the assignments
constant on the β-cycles. The surviving weight is the product along π.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Routing
open Bouquet

variable {S C : Type} {n : ℕ}

/-- Rotation in a numbered block. -/
def cycle (e : S ≃ Fin n) := e.trans ((finRotate n).trans e.symm)

theorem rotate_val (i : Fin n) : (finRotate n i).val = (i.val+1) % n := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rcases i with ⟨k,hk⟩
    by_cases h : k < n
    · rw [finRotate_of_lt h]
      exact (Nat.mod_eq_of_lt (Nat.succ_lt_succ h)).symm
    · obtain rfl : k = n := by omega
      rw [finRotate_last']
      exact (Nat.mod_self _).symm

theorem rotate_constant (f : Fin n → Bool) (h : ∀ j, f (finRotate n j) = f j)
    (i j : Fin n) : f i = f j := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have all (k : ℕ) (hk : k < n+1) : f ⟨k,hk⟩ = f 0 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have ht : k < n := by omega
        have e := h ⟨k,ht.trans_le n.le_succ⟩
        rw [finRotate_of_lt ht] at e
        exact e.trans (ih _)
    exact (all _ i.isLt).trans (all _ j.isLt).symm

theorem cycle_constant (e : S ≃ Fin n) (f : S → Bool)
    (h : ∀ j, f (cycle e j) = f j) (i j : S) : f i = f j := by
  have a (k : Fin n) : f (e.symm (finRotate n k)) = f (e.symm k) := by
    simpa only [cycle,Equiv.trans_apply,Equiv.apply_symm_apply] using h (e.symm k)
  simpa only [Equiv.symm_apply_apply] using
    rotate_constant (fun k => f (e.symm k)) a (e i) (e j)

variable (e : S ≃ Fin n) (π β : Equiv.Perm S)

def cover : Cover where
  n := n
  π := (e.symm.trans π).trans e
  η := ((e.symm.trans π).trans β).trans e

theorem diagonal (a : Fin n → Bool) (π η : Equiv.Perm (Fin n)) :
    (∑ b : Fin n → Bool, ∏ j, T (Cover.args (a j) (a (π j)) (b j) (b (η j)))) =
      ∏ j, T (Cover.args (a j) (a (π j)) (a j) (a (η j))) := by
  apply Finset.sum_eq_single_of_mem a (Finset.mem_univ _)
  intro b _ h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (Ne.symm h)
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [T,Cover.args,hj])

variable [Fintype S] [Fintype C]

theorem evaluate (color : C → S → Bool) (inj : Function.Injective color)
    (inv : ∀ c j, color c (β j) = color c j)
    (complete : ∀ f : S → Bool, (∀ j, f (β j) = f j) → ∃ c, color c = f) :
    (cover e π β).value T =
      ∑ c, ∏ j, table (color c j) (color c (π j)) := by
  change (∑ a : Fin n → Bool, ∑ b : Fin n → Bool, ∏ j, T
    (Cover.args (a j) (a (((e.symm.trans π).trans e) j)) (b j)
      (b ((((e.symm.trans π).trans β).trans e) j)))) = _
  let enc := fun c : C => fun j : Fin n => color c (e.symm j)
  have hinj : Function.Injective enc := by
    intro a b h
    apply inj
    funext j
    simpa only [enc,Equiv.symm_apply_apply] using congrFun h (e j)
  symm
  refine Fintype.sum_of_injective enc hinj _ _ ?_ ?_
  · intro a ha
    rw [diagonal a ((e.symm.trans π).trans e) (((e.symm.trans π).trans β).trans e)]
    have bad : ¬∀ j, a (e (β j)) = a (e j) := by
      intro good
      obtain ⟨c,hc⟩ := complete (fun j => a (e j)) good
      exact ha ⟨c,funext (fun j => by simp [enc,hc])⟩
    obtain ⟨j,hj⟩ := not_forall.mp bad
    refine Finset.prod_eq_zero (Finset.mem_univ (e (π.symm j))) ?_
    simp [T,Cover.args,Ne.symm hj]
  · intro c
    rw [diagonal (enc c) ((e.symm.trans π).trans e) (((e.symm.trans π).trans β).trans e)]
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl ?_
    intro j _
    simp [T,Cover.args,enc,inv]

end Holant.Cook.Routing
