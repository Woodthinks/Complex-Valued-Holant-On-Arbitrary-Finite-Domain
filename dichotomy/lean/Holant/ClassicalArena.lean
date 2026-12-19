import Holant.ClassicalChoices

/-!
# Collecting local register gates

A single placement holds all positions of a local array in incidence
order. Tensor products, the outer product of the available ket, and
the copies of the local labels are constructed in that placement.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Assembly

open Change

variable {C D I X Y : Type} [Fintype I] [DecidableEq I] {B K : I → Type}
  (P : ∀ i, Placement C D (B i)) (T : ∀ i, Placement C D (K i))

def arena : Placement C D (Config B) where
  bundle := ports P Finset.univ
  sign c p := (P p.1).sign c p.2
  basis :=
    { toFun := fun x i => (P i).basis (fun c u => x c ⟨⟨i,Finset.mem_univ _⟩,u⟩)
      invFun := fun a c p => (P p.1).basis.symm (a p.1) c p.2
      left_inv := by
        intro x
        funext c p
        simp
        rfl
      right_inv := by
        intro a
        funext i
        exact (P i).basis.apply_symm_apply (a i) }

def zip (B K : I → Type) : (Config B × Config K) ≃ Config (fun i => B i × K i) where
  toFun := fun u i => (u.1 i,u.2 i)
  invFun := fun u => (fun i => (u i).1,fun i => (u i).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem arena_pair : Placement.Order ((arena P).pair (arena T))
    (arena (fun i => (P i).pair (T i))) (zip B K) :=
  ⟨fun c => Equiv.sigmaSumDistrib
    (fun i : (Finset.univ : Finset I) => (P i).bundle.port c)
    (fun i : (Finset.univ : Finset I) => (T i).bundle.port c),fun _ _ => rfl⟩

variable {P} {s : Finset I} {M : Change.Bundle B s X} {N : Change.Bundle B sᶜ Y}
  {Q : Placement C D X} {R : Placement C D Y}

theorem Layout.split_order (L : Layout P M Q) (A : Layout P N R) :
    Placement.Order (arena P) (Q.pair R) (M.split N rfl) := by
  let H := L.pair A disjoint_compl_right (show (Finset.univ : Finset I) = s ∪ sᶜ by simp)
  have h : Placement.Order (Q.pair R) (arena P) (M.split N rfl).symm := by
    refine ⟨H.slots,fun x y => ?_⟩
    apply (M.split N rfl).injective
    rw [Equiv.apply_symm_apply]
    exact H.collected x y
  exact h.inverse

variable [Fintype C] [DecidableEq C] [Fintype D]
  {base : Cook.Directed.Bundle C} {S : Set (Gate base D)} {f : Config B → ℂ}

theorem Available.whole (h : Available P S f) :
    (arena P).Allows S (vecMulVec f (star f)) := h

variable [DecidableEq D] [Nonempty D] [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (B i)] [∀ i, Nonempty (B i)]

omit [∀ i, Fintype (B i)] in
theorem singleton_gate (H : Physical S) (U : ∀ i, Op (B i)) (i : I)
    (h : (P i).Allows S (U i)) : (arena P).Allows S (kron (select U {i})) := by
  let A := Change.Bundle.one B i
  let B' := Change.Bundle.view B ({i}ᶜ)
  let t := A.split B' rfl
  have h1 : (space P ({i}ᶜ)).Allows S 1 := Placement.allows_one H.identity H.ports
  have he : kron (select U {i}) = (U i ⊗ₖ (1 : Op (Slice B ({i}ᶜ)))).submatrix t t := by
    ext x y
    rw [select_one]
    change _ = U i (x i) (y i) * (1 : Op (Slice B ({i}ᶜ))) (B'.read x) (B'.read y)
    rw [Matrix.one_apply]
    split <;> simp
  rw [he]
  exact ((single P i).split_order (view P _)).move (h.pair h1)

theorem kron_gate (H : Physical S) (U : ∀ i, Op (B i))
    (h : ∀ i, (P i).Allows S (U i)) : (arena P).Allows S (kron U) := by
  have ha (s : Finset I) : (arena P).Allows S (kron (select U s)) := by
    induction s using Finset.induction_on with
    | empty =>
      have he : select U ∅ = fun i => 1 := by funext i; simp [select]
      rw [he,kron_one]
      exact Placement.allows_one H.identity H.ports
    | @insert i s hi ih =>
      rw [adjoin U hi]
      exact (singleton_gate H U i (h i)).mul ih
  have hu : select U Finset.univ = U := by funext i; simp [select]
  exact hu ▸ ha Finset.univ

end Assembly

end Holant.Pauli

