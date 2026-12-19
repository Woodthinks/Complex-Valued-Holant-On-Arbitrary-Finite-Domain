import Holant.ClassicalBend

/-!
# The physical incidence circuit

Given the usual evaluation pair and the same-sector gate on a matrix
space, this circuit supplies the ternary multiplication table. It uses
one conditional transpose, three parallel controls, and a single trace
against the triangle state.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker

namespace Triangle

open Mixing

variable {X Y Z W I J : Type} [Fintype I] [Fintype J] {ι : Type} {β : ι → Type}
  {Γ : TypedReturns β}
  {a : Tag β X} {b : Tag β Y} {c : Tag β Z} {d : Tag β W}
  {E : I → Op X} {F : J → Op Y} {U : I → Op Z} {V : J → Op W}

def together (E : I → Op X) (F : J → Op Y) : I × J → Op (X × Y) :=
  fun p => E p.1 ⊗ₖ F p.2

theorem pair_control (he : Register.control E U ∈ Γ.gates (a.pair c))
    (hf : Register.control F V ∈ Γ.gates (b.pair d)) :
    Register.control (together E F) (together U V) ∈ Γ.gates ((a.pair b).pair (c.pair d)) := by
  have h : Register.control (together E F) (together U V) =
      (Register.control E U ⊗ₖ Register.control F V).submatrix
        (weave X Y Z W) (weave X Y Z W) := by
    ext ⟨⟨x,y⟩,⟨z,w⟩⟩ ⟨⟨x',y'⟩,⟨z',w'⟩⟩
    change _ = Register.control E U (x,z) (x',z') * Register.control F V (y,w) (y',w')
    simp only [Register.control,together,Fintype.sum_prod_type,Matrix.sum_apply,
      Matrix.kronecker_apply,Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h]
  exact Γ.order (weave_layout _ _ _ _) _ (Γ.pair _ he _ hf)

theorem close_control [Fintype X] [DecidableEq X] [Fintype Z] {K : Op Z}
    (he : Register.control E U ∈ Γ.gates (a.pair c))
    (hk : K ∈ Γ.gates c) :
    (∑ i, trace (U i * K) • E i) ∈ Γ.gates a := by
  have h : left (Register.control E U * ((1 : Op X) ⊗ₖ K)) = ∑ i, trace (U i * K) • E i := by
    simp only [Register.control,Matrix.sum_mul,← Matrix.mul_kronecker_mul,Matrix.mul_one,
      left_sum,left_tensor]
  rw [← h]
  exact Γ.trace _ (Γ.mul _ he _ (Γ.pair _ Γ.one _ hk))

variable [Fintype X] [DecidableEq X] [Zero I]
  {a' : Tag β X} {P : I → Op (X × X)}

theorem cube_mem (h : Register.Resolution P)
    (Q : Splitting X I) (he : ∀ i, Q.proj i = matrixProject (P i))
    (hw : wire X ∈ Γ.gates (a.pair a'))
    (hp : Register.control P P ∈ Γ.gates ((a.pair a').pair (a.pair a'))) :
    Reader.cube P Q.weight ∈ Γ.gates (((a.pair a').pair (a.pair a')).pair (a.pair a')) := by
  have ht := dual_control (wire_pair hw (wire_reverse hw)) hp
  have hg := close_control (pair_control (pair_control hp ht) hp) (state_mem hw)
  let G := together (together P P) P
  have hg' : (∑ p : (I × I) × I, trace (cell P p.1.1 p.1.2 p.2 * state X) • G p) ∈
      Γ.gates (((a.pair a').pair (a.pair a')).pair (a.pair a')) := hg
  simp only [weight h Q he,Fintype.sum_prod_type] at hg'
  unfold Reader.cube Reader.controlled
  rw [Fintype.sum_prod_type]
  exact hg'


end Triangle

end Holant.Pauli

