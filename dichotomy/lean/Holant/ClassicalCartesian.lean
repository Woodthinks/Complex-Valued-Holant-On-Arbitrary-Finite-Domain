import Holant.ClassicalArena

/-!
# Cartesian products of local controls

The simultaneous equality operator is a tensor product of the
individual equalities. Multiplying by the ket density between two
such equalities gives every projected component in one controlled
array, retaining zero components.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Conditional

open Change Assembly

variable {I : Type} [Fintype I] [DecidableEq I] {B J : I → Type}
  [∀ i, Fintype (B i)] [∀ i, Fintype (J i)] {E : ∀ i, J i → Op (B i)}

def family (E : ∀ i, J i → Op (B i)) (a : Config J) : Op (Config B) :=
  kron (fun i => E i (a i))

omit [∀ i, Fintype (J i)] in
theorem family_sectors (h : ∀ i, Sectors (E i)) : Sectors (family E) where
  adj a := by simp only [family,kron_star,fun i => (h i).adj]
  idem a := by simp only [family,kron_mul,fun i => (h i).idem]
  orth a b hab := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hab
    rw [family,family,kron_mul]
    ext x y
    rw [kron,Matrix.of_apply,Matrix.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [(h i).orth _ _ hi,Matrix.zero_apply])
  live a := by
    have hl (i : I) : ∃ x y, E i (a i) x y ≠ 0 := by
      by_contra! hz
      exact (h i).live _ (Matrix.ext hz)
    choose x y hx using hl
    intro hz
    have he : family E a x y ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => hx i
    exact he (by rw [hz,Matrix.zero_apply])

omit [∀ i, Fintype (B i)] in
theorem family_sum (E : ∀ i, J i → Op (B i)) :
    ∑ a, family E a = kron (fun i => ∑ j, E i j) := by
  ext x y
  simp only [family,kron,Matrix.sum_apply,Matrix.of_apply,Fintype.prod_sum]

omit [∀ i, Fintype (B i)] in
theorem family_gate (E : ∀ i, J i → Op (B i)) :
    Register.control (family E) (family E) =
      (kron (fun i => Register.control (E i) (E i))).submatrix (zip B B) (zip B B) := by
  ext ⟨x,y⟩ ⟨u,v⟩
  simp only [Register.control,family,kron,Matrix.sum_apply,Matrix.of_apply,Matrix.submatrix_apply,
    Matrix.kronecker_apply,Fintype.prod_sum,← Finset.prod_mul_distrib]
  rfl

variable {X L : Type} [Fintype X] [DecidableEq X] [Fintype L] {F : L → Op X}

theorem Sectors.project (h : Sectors F) (v : X → ℂ) :
    Register.control F F * ((1 : Op X) ⊗ₖ vecMulVec v (star v)) * Register.control F F =
      Register.control F (fun i => vecMulVec (F i *ᵥ v) (star (F i *ᵥ v))) := by
  have he : Register.control F F * ((1 : Op X) ⊗ₖ vecMulVec v (star v)) =
      Register.control F (fun i => F i * vecMulVec v (star v)) := by
    simp only [Register.control,Matrix.sum_mul,← Matrix.mul_kronecker_mul,Matrix.mul_one]
  rw [he,h.mul]
  simp only [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.star_mulVec,h.adj]

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} {Q : Placement C D X}
  {P : ∀ i, Placement C D (B i)} [∀ i, DecidableEq (B i)] [∀ i, Nonempty (B i)]

theorem copied_family (H : Physical S)
    (hg : ∀ i, ((P i).pair (P i)).Allows S (Register.control (E i) (E i))) :
    ((arena P).pair (arena P)).Allows S (Register.control (family E) (family E)) := by
  rw [family_gate]
  exact (arena_pair P P).move (kron_gate H _ hg)

theorem conditioned (H : Physical S) (h : ∀ i, Sectors (E i))
    (hg : ∀ i, ((P i).pair (P i)).Allows S (Register.control (E i) (E i)))
    {v : Config B → ℂ} (hv : Available P S v) :
    ((arena P).pair (arena P)).Allows S
      (Register.control (family E) (fun a => vecMulVec (family E a *ᵥ v) (star (family E a *ᵥ v)))) := by
  have hi : (arena P).Allows S 1 := Placement.allows_one H.identity H.ports
  have hc := copied_family H hg
  rw [← (family_sectors h).project]
  exact (hc.mul (hi.pair hv.whole)).mul hc

end Conditional

end Holant.Pauli

