import Holant.ClassicalTriangle

/-!
# Evaluation pairs and controlled transposition

A pair of opposite wire types carries the unnormalized identity vector.
Closing a workspace against this vector realizes the ordinary transpose
of its conditional operator. These formulas use multiplication and
contraction only.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker

namespace Triangle

open Mixing

variable {X Y I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype I] [DecidableEq I] {ι : Type} {β : ι → Type}
    {a d : Tag β X} {b : Tag β Y} {Γ : TypedReturns β}

def wire (X : Type) [DecidableEq X] : Op (X × X) :=
  Matrix.of fun p q => delta p.1 p.2 * delta q.1 q.2

omit [Fintype X] in
theorem wire_reverse (h : wire X ∈ Γ.gates (a.pair d)) : wire X ∈ Γ.gates (d.pair a) := by
  have he : (wire X).submatrix (Equiv.prodComm X X) (Equiv.prodComm X X) = wire X := by
    ext ⟨x,y⟩ ⟨u,v⟩
    simp [wire,delta,eq_comm]
  rw [← he]
  exact Γ.order (.swap _ _) _ h

omit [Fintype X] [Fintype Y] in
theorem wire_pair (h : wire X ∈ Γ.gates (a.pair d)) {c : Tag β Y}
    (k : wire Y ∈ Γ.gates (b.pair c)) : wire (X × Y) ∈ Γ.gates ((a.pair b).pair (d.pair c)) := by
  have he : (wire X ⊗ₖ wire Y).submatrix (weave X Y X Y) (weave X Y X Y) = wire (X × Y) := by
    ext ⟨⟨x,y⟩,⟨u,v⟩⟩ ⟨⟨r,s⟩,⟨t,w⟩⟩
    change wire X (x,u) (r,t) * wire Y (y,v) (s,w) = _
    by_cases hx : x = u <;> by_cases hr : r = t <;> simp [wire,delta,hx,hr]
  rw [← he]
  exact Γ.order (weave_layout _ _ _ _) _ (Γ.pair _ h _ k)

theorem bent (A : Op (Y × X)) (y v : Y) (x u : X) :
    left (firstThird X A * lastTwo Y (wire X)) (y,x) (v,u) = A (y,u) (v,x) := by
  simp [left,Matrix.mul_apply,Fintype.sum_prod_type,firstThird,lastTwo,across,
    Matrix.one_apply,wire,delta]

omit [DecidableEq I] in
theorem dual_control (h : wire X ∈ Γ.gates (a.pair d))
    {E : I → Op Y} {F : I → Op X}
    (e : Register.control E F ∈ Γ.gates (b.pair a)) :
    Register.control E (fun i => (F i)ᵀ) ∈ Γ.gates (b.pair d) := by
  have he : Register.control E (fun i => (F i)ᵀ) =
      left (firstThird X (Register.control E F) * lastTwo Y (wire X)) := by
    ext ⟨y,x⟩ ⟨v,u⟩
    rw [bent]
    simp only [Register.control,Matrix.sum_apply,Matrix.kronecker_apply,Matrix.transpose_apply]
  rw [he]
  exact Γ.trace _ (Γ.mul _ (TypedReturns.firstThird_mem d e) _
    (TypedReturns.lastTwo_mem b (wire_reverse h)))

def wiring (X : Type) : Slots X ≃ Slots X :=
  (((weave X X X X).prodCongr (Equiv.refl (X × X))).trans
    (Equiv.prodAssoc _ _ _)).trans (((Equiv.refl _).prodCongr (weave X X X X)).trans
      (Equiv.prodAssoc _ _ _).symm)

omit [Fintype X] [DecidableEq X] in
theorem wiring_layout (a d : Tag β X) :
    Arrange (((a.pair d).pair (d.pair a)).pair (a.pair d))
      (((a.pair d).pair (d.pair a)).pair (a.pair d)) (wiring X) :=
  .seq (.seq (.parallel (weave_layout _ _ _ _) (.same _)) (.assoc _ _ _))
    (.seq (.parallel (.same _) (weave_layout _ _ _ _)) (.inverse (.assoc _ _ _)))

theorem state_eq :
    state X = ((wire X ⊗ₖ wire X) ⊗ₖ wire X).submatrix (wiring X) (wiring X) := by
  ext ⟨⟨⟨m,d⟩,⟨r,n⟩⟩,⟨a,b⟩⟩ ⟨⟨⟨m',d'⟩,⟨r',n'⟩⟩,⟨a',b'⟩⟩
  change ket X (((m,d),(r,n)),(a,b)) * star (ket X (((m',d'),(r',n')),(a',b'))) =
    (wire X (m,r) (m',r') * wire X (d,a) (d',a')) * wire X (n,b) (n',b')
  simp only [ket_entry,star_mul,delta_star,wire,Matrix.of_apply]
  ac_rfl

theorem state_mem (h : wire X ∈ Γ.gates (a.pair d)) :
    state X ∈ Γ.gates (((a.pair d).pair (d.pair a)).pair (a.pair d)) := by
  rw [state_eq]
  exact Γ.order (wiring_layout _ _) _ (Γ.pair _ (Γ.pair _ h _ (wire_reverse h)) _ h)


end Triangle

end Holant.Pauli

