import Holant.ClassicalFiniteMenu
import Holant.ClassicalLineRead
import Holant.MachineEigenlines

/-!
# Inversion of line expectations

A complete orthogonal operator basis reconstructs every product of
a ket entry and a dual entry. The eigenline predicate and a common
operator period put all line expectations in a fixed finite set.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli
namespace FiniteForm

open Matrix Channel Quadratic
open scoped Classical

variable {X G : Type} [Fintype X] [Fintype G]

def reading (Q : G → Op X) : Matrix (X × X) G ℂ := Matrix.of fun p i => Q i p.1 p.2

def Orthogonal (Q : G → Op X) : Prop :=
  ∀ i j, trace ((Q i)ᴴ * Q j) = if i = j then (Fintype.card X : ℂ) else 0

variable {Q : G → Op X}

omit [Fintype G] in
theorem Orthogonal.gram [DecidableEq G] (h : Orthogonal Q) :
    (reading Q)ᴴ * reading Q = (Fintype.card X : ℂ) • (1 : Op G) := by
  ext i j
  rw [Matrix.smul_apply,Matrix.one_apply]
  change star (pack (Q i)) ⬝ᵥ pack (Q j) = _
  rw [pack_trace,h]
  split <;> simp

theorem Orthogonal.inverse [DecidableEq X] [Nonempty X] (h : Orthogonal Q)
    (hc : Fintype.card G = Fintype.card X ^ 2) :
    ((reading Q)ᴴ)ᵀ * (reading Q)ᵀ = (Fintype.card X : ℂ) • (1 : Op (X × X)) := by
  have hu : (Fintype.card X : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := X)
  have hw : reading Q * ((Fintype.card X : ℂ)⁻¹ • (reading Q)ᴴ) = 1 := by
    refine (Matrix.mul_eq_one_comm_of_card_eq (X × X) G ℂ
      (by rw [Fintype.card_prod,hc,pow_two])).mpr ?_
    rw [Matrix.smul_mul,h.gram,smul_smul,inv_mul_cancel₀ hu,one_smul]
  rw [Matrix.mul_smul] at hw
  have hg := congrArg ((Fintype.card X : ℂ) • ·) hw
  rw [smul_smul,mul_inv_cancel₀ hu,one_smul] at hg
  rw [← Matrix.transpose_mul,hg,Matrix.transpose_smul,Matrix.transpose_one]

omit [Fintype G] in
theorem forward (Q : G → Op X) (x y : X → ℂ) :
    (reading Q)ᵀ *ᵥ (fun p => y p.1 * x p.2) = fun i => y ⬝ᵥ (Q i *ᵥ x) := by
  funext i
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,reading,Matrix.transpose_apply,
    Matrix.of_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem Orthogonal.recover [DecidableEq X] [Nonempty X] (h : Orthogonal Q)
    (hc : Fintype.card G = Fintype.card X ^ 2) (x y : X → ℂ) (a b : X) :
    y a * x b = (∑ i, star (Q i a b) * (y ⬝ᵥ (Q i *ᵥ x))) / (Fintype.card X : ℂ) := by
  have u := congrArg (fun R => R *ᵥ (fun p => y p.1 * x p.2)) (h.inverse hc)
  rw [← Matrix.mulVec_mulVec,forward,Matrix.smul_mulVec,Matrix.one_mulVec] at u
  have hu : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := X)
  rw [eq_div_iff hu,mul_comm]
  exact (congrFun u (a,b)).symm

omit [Fintype G] in
theorem phase [DecidableEq X] {e : ℕ} {A : Op X} {x y : X → ℂ}
    (he : 0 < e) (hp : A^e = 1) (hx : x ≠ 0) (h : Follows x y A) :
    y ⬝ᵥ (A *ᵥ x) ∈ (Menu.phases e he).values := by
  let c := y ⬝ᵥ (A *ᵥ x)
  by_cases u : c = 0
  · exact Set.mem_insert_iff.mpr (.inl u)
  have a (n : ℕ) : A^n *ᵥ x = c^n • x := by
    induction n with
    | zero => rw [pow_zero,pow_zero,Matrix.one_mulVec,one_smul]
    | succ n ih =>
      rw [pow_succ',← Matrix.mulVec_mulVec,ih,Matrix.mulVec_smul,h u,smul_smul,pow_succ]
  have b := a e
  rw [hp,Matrix.one_mulVec] at b
  have heq : c^e = 1 := by
    apply smul_left_injective ℂ hx
    change c^e • x = (1 : ℂ) • x
    rw [one_smul,b.symm]
  exact Set.mem_insert_iff.mpr (.inr ((Polynomial.mem_nthRootsFinset he _).mpr heq))

def entries (M : Menu) (n e : ℕ) (he : 0 < e) : Menu :=
  ((M.conjugate.mul (Menu.phases e he)).sums (n^2)).div (Menu.ranks n)

theorem Orthogonal.entry [DecidableEq X] [Nonempty X]
    (h : Orthogonal Q) (hc : Fintype.card G = Fintype.card X ^ 2)
    {M : Menu} {n e : ℕ} (hd : Fintype.card X ≤ n) (he : 0 < e)
    (hm : ∀ i a b, Q i a b ∈ M.values) (hp : ∀ i, Q i^e = 1)
    {x y : X → ℂ} (hx : x ≠ 0) (ht : ∀ i, Follows x y (Q i)) (a b : X) :
    y a * x b ∈ (entries M n e he).values := by
  rw [h.recover hc x y a b]
  refine ⟨_,?_,_,⟨_,hd,rfl⟩,rfl⟩
  refine Menu.sum (fun i => ?_) (hc.le.trans (Nat.pow_le_pow_left hd _))
  exact ⟨_,⟨_,hm i a b,rfl⟩,_,phase he (hp i) hx (ht i),rfl⟩

def ratios (M : Menu) (n e : ℕ) (he : 0 < e) : Menu :=
  (entries M n e he).div (entries M n e he)

theorem Orthogonal.ratio [DecidableEq X] [Nonempty X]
    (h : Orthogonal Q) (hc : Fintype.card G = Fintype.card X ^ 2)
    {M : Menu} {n e : ℕ} (hd : Fintype.card X ≤ n) (he : 0 < e)
    (hm : ∀ i a b, Q i a b ∈ M.values) (hp : ∀ i, Q i^e = 1)
    {x y : X → ℂ} (hy : y ≠ 0) (ht : ∀ i, Follows x y (Q i))
    {b : X} (hb : x b ≠ 0) (z : X) :
    x z / x b ∈ (ratios M n e he).values := by
  have hx : x ≠ 0 := fun h0 => hb (congrFun h0 _)
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hy
  have w := h.entry hc hd he hm hp hx ht a
  exact ⟨_,w z,_,w b,mul_div_mul_left _ _ (show y a ≠ 0 from ha)⟩

end FiniteForm

end Holant.Pauli

