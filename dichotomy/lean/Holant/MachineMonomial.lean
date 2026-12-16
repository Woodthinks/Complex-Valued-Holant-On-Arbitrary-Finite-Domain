import Holant.MachineInterpolation

/-!
# Product signals from a fixed alphabet

All products of at most m entries occur among (m+1)^d monomials, where
d is the number of letters. Their exponents are ordinary base-(m+1)
digits of a unary index. The list deliberately retains all collisions.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle

variable {I K : Type} [Fintype I] [Field K]

def place (m k i : ℕ) := k / m^i % m

theorem positions (m : ℕ) (hm : 0 < m) {d : ℕ} (v : Fin d → ℕ)
    (h : ∀ i, v i < m) :
    ∃ k : Fin (m^d), ∀ i, place m k.val i.val = v i := by
  induction d with
  | zero => exact ⟨⟨0,by simp⟩,fun i => i.elim0⟩
  | succ d ih =>
    obtain ⟨k,hk⟩ := ih (fun i => v i.succ) (fun i => h i.succ)
    have small : v 0 + m*k.val < m^(d+1) := by
      calc
        _ < m + m*k.val := Nat.add_lt_add_right (h 0) _
        _ = m * (k.val+1) := by rw [Nat.mul_succ,Nat.add_comm]
        _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ k.isLt
    refine ⟨⟨_,small⟩,?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [place,Fin.val_zero,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (h 0)]
    · simp only [place,Fin.val_succ,pow_succ',← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt (h 0),Nat.zero_add]
      exact hk j

def listSize (I : Type) [Fintype I] (m : ℕ) := (m+1)^Fintype.card I

def monomial (w : I → K) (m : ℕ) (k : Fin (listSize I m)) :=
  ∏ i, w i ^ place (m+1) k.val ((Fintype.equivFin I) i).val

theorem enumeration (w : I → K) (m : ℕ) (v : I → ℕ) (h : ∀ i, v i ≤ m) :
    ∃ k : Fin (listSize I m), monomial w m k = ∏ i, w i ^ v i := by
  obtain ⟨k,hk⟩ := positions (m+1) (Nat.succ_pos _)
    (fun i => v ((Fintype.equivFin I).symm i)) (fun _ => Nat.lt_succ_of_le (h _))
  refine ⟨k,Finset.prod_congr rfl ?_⟩
  intro i _
  rw [hk,Equiv.symm_apply_apply]

theorem product_list (w : I → K) {J : Type} [Fintype J] (label : J → I) (p : J → ℕ)
    (m : ℕ) (hm : ∑ j, p j ≤ m) :
    ∃ k : Fin (listSize I m), monomial w m k = ∏ j, (w (label j)) ^ p j := by
  classical
  let v := fun i => ∑ j, if label j = i then p j else 0
  have h (i) : v i ≤ m := by
    apply le_trans _ hm
    exact Finset.sum_le_sum (fun j _ => by split <;> simp)
  obtain ⟨k,hk⟩ := enumeration w m v h
  refine ⟨k,hk.trans ?_⟩
  simp only [v,← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl ?_
  intro j _
  rw [Finset.prod_eq_single_of_mem (label j) (Finset.mem_univ _)]
  · simp
  · intro i _ e
    simp [Ne.symm e]

variable {A X : Type} [CommRing A] {d : ℕ} {φ : A →+* K} {B : Frame d A}
variable {ε : Bool} {ok : Answer → Prop} {enc : X → Word} {m : X → ℕ}

theorem Unary.listSize (h : Unary ε ok enc m) (I : Type) [Fintype I] :
    Unary ε ok enc (fun x => Oracle.listSize I (m x)) :=
  (h.add (.const _ 1)).pow (Fintype.card I)

namespace Exact

theorem monomials (w : I → K) (hw : ∀ i, Fractional φ (w i)) (hm : Unary ε ok enc m) :
    Exact ε ok (atIndex enc (fun x => listSize I (m x))) B φ
      (fun y => monomial w (m y.1) y.2) := by
  let n := fun x => listSize I (m x)
  have b := (hm.add (.const _ 1)).atBase n
  have k := Unary.index (ε := ε) (ok := ok) enc n
  exact product_fixed (u := fun (y : Range n) i => w i ^ place (m y.1+1) y.2.val
    ((Fintype.equivFin I) i).val) (fun i =>
      (constant _ B (hw i)).pow ((k.div (b.pow _)).mod b))

end Exact
end Holant.Oracle
