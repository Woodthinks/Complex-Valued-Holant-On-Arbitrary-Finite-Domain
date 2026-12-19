import Holant.ClassicalSlotUpdate

/-!
# Slot grids of a physical register

Every label has its own tensor factor dimensions. The labels on one
register use a common set of formal positions, so that each exchange
is specified without learning the current label.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot

open Change Conditional Replay

variable {X J : Type} [Fintype X] [Fintype J] {E : J → Op X}

structure Grid (E : J → Op X) where
  I : Type
  [positions : Fintype I]
  [test : DecidableEq I]
  T : J → I → Type
  [dim : ∀ j i, Fintype (T j i)]
  [eq : ∀ j i, DecidableEq (T j i)]
  [live : ∀ j i, Nonempty (T j i)]
  V : ∀ j, Matrix X (Config (T j)) ℂ
  iso : ∀ j, (V j)ᴴ * (V j) = 1
  supp : ∀ j, V j * (V j)ᴴ = E j

attribute [instance] Grid.positions Grid.test Grid.dim Grid.eq Grid.live

namespace Grid

variable (L : Grid E)

def gate (s : Finset L.I) := ∑ j, exchange (L.V j) s

theorem empty : L.gate ∅ = Register.control E E := by
  simp only [gate,exchange_empty,L.supp,Register.control]

theorem whole [DecidableEq X] :
    L.gate Finset.univ = flipGate (Equiv.prodComm X X) * Register.control E E := by
  simp only [gate,exchange_all,L.supp,Register.control,Matrix.mul_sum]

omit [Fintype J] in
theorem fixed (j : J) (s : Finset L.I) :
    (E j ⊗ₖ E j) * exchange (L.V j) s = exchange (L.V j) s ∧
    exchange (L.V j) s * (E j ⊗ₖ E j) = exchange (L.V j) s := by
  rw [← L.supp,← exchange_empty,← exchange_union (L.iso j) (Finset.disjoint_empty_left _),
    ← exchange_union (L.iso j) (Finset.disjoint_empty_right _),Finset.empty_union,Finset.union_empty]
  exact ⟨rfl,rfl⟩

omit [Fintype J] in
theorem apart (h : Sectors E) {j k : J} (hjk : j ≠ k) (s t : Finset L.I) :
    exchange (L.V j) s * exchange (L.V k) t = 0 := by
  rw [← (L.fixed j s).2,← (L.fixed k t).1,Matrix.mul_assoc,
    ← Matrix.mul_assoc (E j ⊗ₖ E j),← Matrix.mul_kronecker_mul,h.orth _ _ hjk,
    Matrix.zero_kronecker,Matrix.zero_mul,Matrix.mul_zero]

theorem union (h : Sectors E) {s t : Finset L.I} (hs : Disjoint s t) :
    L.gate (s ∪ t) = L.gate s * L.gate t := by
  rw [gate,gate,gate,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ _),exchange_union (L.iso j) hs]
  exact fun k _ hk => L.apart h hk.symm s t

theorem square (h : Sectors E) (s : Finset L.I) :
    L.gate s * L.gate s = L.gate ∅ := by
  rw [gate,gate,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ _),
    exchange_square (L.iso j),exchange_empty]
  exact fun k _ hk => L.apart h hk.symm s s

variable {testGate : Op (X × X) → Prop}

structure Test (E : J → Op X) (testGate : Op (X × X) → Prop) : Prop where
  sectors : Sectors E
  empty : testGate (Register.control E E)
  mul : ∀ {A B}, testGate A → testGate B → testGate (A * B)

def Ready (L : Grid E) (testGate : Op (X × X) → Prop) : Prop :=
  ∀ i, testGate (L.gate {i})

variable {L}

theorem Ready.all (h : L.Ready testGate) (ht : Test E testGate) (s : Finset L.I) :
    testGate (L.gate s) := by
  induction s using Finset.induction_on with
  | empty => rw [L.empty]; exact ht.empty
  | @insert a s ha h' =>
    rw [← Finset.singleton_union,L.union ht.sectors (by simpa using ha)]
    exact ht.mul (h a) h'

theorem paired (h : Sectors E) (a b : L.I) (hab : a ≠ b) :
    L.gate {a} * L.gate {a,b} = L.gate {b} := by
  have he := L.union h (s := {a}) (t := {b}) (by simpa using hab)
  rw [Finset.singleton_union] at he
  rw [he,← Matrix.mul_assoc,L.square h,← L.union h (Finset.disjoint_empty_left _),
    Finset.empty_union]

variable {α C D : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {base : Cook.Directed.Bundle C} {S : Set (Gate base D)}
  {P : Placement C D X} {A : Audience α D} {R : Placement α D X} {K : Op X}

def allowed (P : Placement C D X) (S : Set (Gate base D)) (A : Audience α D)
    (R : Placement α D X) (M : Op (X × X)) : Prop :=
  (P.pair P).Allows S M ∧ A.double R M

theorem allowed_test (h : RegisterAt A R S P K E) : Test E (allowed P S A R) := by
  refine ⟨h.sectors,⟨h.gate,?_⟩,fun ha hb => ⟨ha.1.mul hb.1,?_⟩⟩
  · intro W hw
    exact W.sum (fun i => W.pair (h.has i W hw) (h.has i W hw))
  intro W hw
  exact W.mul (ha.2 W hw) (hb.2 W hw)

variable [DecidableEq D] [Nonempty D] [DecidableEq X]

omit [Fintype X] in
theorem flip_physical (H : Physical S) (P : Placement C D X) :
    (P.pair P).Allows S (flipGate (Equiv.prodComm X X)) := by
  have h : (P.pair P.dual).Allows S 1 := Placement.allows_one H.identity H.ports
  have e : flipGate (Equiv.prodComm X X) = shuffle (1 : Op (X × X)) := by
    ext ⟨x,y⟩ ⟨a,b⟩
    simp [shuffle,flipGate,Matrix.one_apply,and_comm,eq_comm]
  rw [e]
  exact h.turn

def atomic (B : Conditional.Basis E) : Grid E where
  I := Unit
  T j _ := Fin (B.n j)
  live j _ := ⟨⟨0,B.live j⟩⟩
  V j := (B.inc j).submatrix id (Equiv.funUnique Unit (Fin (B.n j)))
  iso j := by
    rw [Matrix.conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      B.iso,Matrix.submatrix_one_equiv]
  supp j := by
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id,B.proj]

theorem initial (H : Physical S) (h : RegisterAt A R S P K E)
    (ht : A.double R (flipGate (Equiv.prodComm X X))) :
    (atomic h.sectors.basis).Ready (allowed P S A R) := by
  intro i
  have he : ({i} : Finset (atomic h.sectors.basis).I) = Finset.univ := by
    ext j
    have hh : j = i := Subsingleton.elim (α := Unit) _ _
    simp [hh]
  rw [he,whole]
  have hf : allowed P S A R (flipGate (Equiv.prodComm X X)) := ⟨flip_physical H P,ht⟩
  exact (allowed_test h).mul hf (allowed_test h).empty

end Grid

end Slot

end Holant.Pauli

