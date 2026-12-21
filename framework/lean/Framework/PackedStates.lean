import Framework.FixedShape

/-! Nonempty words of length at most m form the data states. The extra blank in the fixed degree construction supplies exactly the empty word. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Packing


variable {D : Type} {m : ℕ}

abbrev Place (i : Fin m) := Fin (i.val+1)
abbrev Word (D : Type) (m : ℕ) := Σ i : Fin m, Place i → D

def one (a : 0<m) : Fin m := ⟨0,a⟩
def single (D : Type) (a : 0<m) : D ↪ Word D m where
  toFun x := ⟨one a,fun _ => x⟩
  inj' := by
    intro x y h
    have k : (fun _ : Place (one a) => x)=(fun _ => y) := eq_of_heq (Sigma.mk.inj h).2
    exact congrFun k 0

theorem single_read (a : 0<m) (x : D) : (single D a x).2 0=x := rfl

theorem single_word (a : 0<m) (x : Fin 1 → D) :
    (⟨one a,x⟩ : Word D m)=single D a (x 0) := by
  have h : x=(fun _ => x 0) := by funext i;rw [Subsingleton.elim i 0]
  exact congrArg (Sigma.mk (one a)) h

theorem card [Fintype D] :
    Fintype.card (Word D m)+1=∑ i ∈ Finset.range (m+1), Fintype.card D^i := by
  rw [Finset.sum_range_succ']
  simp only [Word,Place,Fintype.card_sigma,Fintype.card_fun,Fintype.card_fin,pow_zero]
  rw [Fin.sum_univ_eq_sum_range (fun i => Fintype.card D ^ (i+1))]

def block (k r : ℕ) := (k-1)/r+1

theorem block_pos (k r : ℕ) : 0<block k r := Nat.succ_pos _

theorem capacity (k : ℕ) {r : ℕ} (h : 0<r) : k ≤ r*block k r := by
  exact Nat.le_of_pred_lt (Nat.lt_mul_div_succ (k-1) h)

theorem least {k r u : ℕ} (k0 : 0<k) (r0 : 0<r) :
    block k r ≤ u ↔ k ≤ r*u := by
  rw [block,Nat.succ_le_iff,Nat.div_lt_iff_lt_mul r0,mul_comm u]
  omega

end Holant.Framework.Packing
