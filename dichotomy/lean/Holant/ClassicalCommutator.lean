import Holant.ClassicalGroup

/-!
# The nondegenerate commutator bicharacter

A projective abelian group basis spans all matrices. Hence a representative
that commutes with every other representative is scalar. The commutator is
therefore a separating alternating character table.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Channel Matrix Quadratic
open scoped MatrixOrder ComplexOrder

variable {X S G : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype S] [Zero S] [Fintype G] [AddCommGroup G]

/-- The group, representatives and trace-dual cap on one recovered position. -/
structure Projective (X G : Type) [Fintype X] [DecidableEq X] [Fintype G] [AddCommGroup G] where
  U : G → Op X
  unit : ∀ x, (U x)ᴴ * U x = 1
  closed : ∀ x y, ∃ c : ℂ, c ≠ 0 ∧ U x * U y = c • U (x+y)
  off : ∀ x ≠ 0, trace (U x) = 0
  basis : ∃ E : Module.Basis G ℂ (Op X), ∀ x, E x = U x

def Lines.projective (T : Lines X S) (h : T.CommutationTest) :
    let _ := T.group h
    Projective X S := by
  let _ := T.group h
  exact {
    U := T.U
    unit := T.unit
    closed := T.closed
    off := fun _ => T.off_trace
    basis := T.P.basis T.positive T.U T.block T.nz
  }

namespace Projective

variable (T : Projective X G)

theorem nz (x : G) : T.U x ≠ 0 := by
  intro h
  exact one_ne_zero (show (1 : Op X) = 0 by rw [← T.unit x,h,Matrix.mul_zero])

theorem prod_ne (x y : G) : T.U x * T.U y ≠ 0 := by
  obtain ⟨c,hc,h⟩ := T.closed x y
  rw [h]
  exact smul_ne_zero hc (T.nz _)

omit [Nonempty X] in
theorem exists_commutator (x y : G) : ∃ c : ℂ, c ≠ 0 ∧ T.U x * T.U y = c • (T.U y * T.U x) := by
  obtain ⟨a,ha,he⟩ := T.closed x y
  obtain ⟨b,hb,hf⟩ := T.closed y x
  refine ⟨a / b,div_ne_zero ha hb,?_⟩
  rw [he,hf,smul_smul,div_mul_cancel₀ _ hb,add_comm]

def commutator (x y : G) := Classical.choose (T.exists_commutator x y)

omit [Nonempty X] in
theorem comm_ne (x y : G) : T.commutator x y ≠ 0 :=
  (Classical.choose_spec (T.exists_commutator x y)).1

omit [Nonempty X] in
theorem swap (x y : G) : T.U x * T.U y = T.commutator x y • (T.U y * T.U x) :=
  (Classical.choose_spec (T.exists_commutator x y)).2

theorem alternating (x : G) : T.commutator x x = 1 := by
  apply smul_left_injective ℂ (T.prod_ne x x)
  exact (T.swap x x).symm.trans (one_smul _ _).symm

theorem reciprocal (x y : G) : T.commutator x y * T.commutator y x = 1 := by
  apply smul_left_injective ℂ (T.prod_ne x y)
  dsimp only
  rw [← smul_smul,← T.swap y x,← T.swap x y,one_smul]

theorem multiply (x y z : G) :
    T.commutator x (y+z) = T.commutator x y * T.commutator x z := by
  obtain ⟨c,hc,he⟩ := T.closed y z
  have hh : T.U x * (T.U y * T.U z) =
      (T.commutator x y * T.commutator x z) • (T.U y * T.U z * T.U x) := by
    rw [← Matrix.mul_assoc,T.swap x y,Matrix.smul_mul,Matrix.mul_assoc,T.swap x z,
      Matrix.mul_smul,smul_smul,← Matrix.mul_assoc]
  rw [he,Matrix.mul_smul,Matrix.smul_mul,T.swap x (y+z),smul_smul,smul_smul] at hh
  have h : c * T.commutator x (y+z) = (T.commutator x y * T.commutator x z) * c :=
    smul_left_injective ℂ (T.prod_ne _ _) hh
  exact mul_left_cancel₀ hc (h.trans (mul_comm _ _))

theorem multiply_left (x y z : G) :
    T.commutator (x+y) z = T.commutator x z * T.commutator y z := by
  apply mul_right_cancel₀ (T.comm_ne z (x+y))
  rw [T.reciprocal,T.multiply z x y,mul_mul_mul_comm,T.reciprocal,T.reciprocal,one_mul]

omit [Nonempty X] in
theorem central {A : Op X} (h : ∀ y, T.U y * A = A * T.U y) (B : Op X) : B * A = A * B := by
  obtain ⟨E,hE⟩ := T.basis
  rw [← E.sum_repr B,Matrix.sum_mul,Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.smul_mul,Matrix.mul_smul,hE,h]

omit [Fintype G] [AddCommGroup G] in
theorem central_scalar {A : Op X} (h : ∀ B, B * A = A * B) : ∃ c : ℂ, A = c • (1 : Op X) := by
  let j : X := Classical.arbitrary X
  refine ⟨A j j,?_⟩
  ext x y
  have he := congrArg (fun M : Op X => M x j) (h (Matrix.single y j 1))
  rw [Matrix.mul_single_apply_same,mul_one] at he
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases hx : x = y
  · subst y
    rw [Matrix.single_mul_apply_same,one_mul] at he
    simp only [↓reduceIte,mul_one,he]
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hx] at he
    simp only [hx,↓reduceIte,mul_zero,he.symm]

theorem separates (x : G) (hx : x ≠ 0) : ∃ b, T.commutator b x ≠ 1 := by
  by_contra! h
  have hc : ∀ b, T.U b * T.U x = T.U x * T.U b := by
    intro b
    rw [T.swap b x,h,one_smul]
  obtain ⟨c,he⟩ := central_scalar (T.central hc)
  have hz := T.off x hx
  rw [he,Matrix.trace_smul,smul_eq_mul,Matrix.trace_one] at hz
  have h0 := (mul_eq_zero.mp hz).resolve_right (Splitting.card_ne (X := X))
  exact T.nz x (by rw [he,h0,zero_smul])

def chars : Characters G G ℂ where
  val := T.commutator
  nz := T.comm_ne
  add := T.multiply
  left := T.multiply_left
  separates := T.separates

omit [Nonempty X] in
include T in
theorem cardinality : Fintype.card G = Fintype.card X ^ 2 := by
  obtain ⟨E,_⟩ := T.basis
  rw [← Module.finrank_eq_card_basis E,Module.finrank_matrix,Module.finrank_self,mul_one,pow_two]

end Projective

end Holant.Pauli

