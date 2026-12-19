import Holant.ClassicalGrid

/-!
# Moving information to fresh copies of a wire

The first exchange exports the right positions. A second exchange
exports the left position and the residual old wire is traced out.
All placements in this construction are copies of the same register.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot.Spread

open Conditional Mixing

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

def join (E : Op X) (R : Op (X × Y)) : Op ((X × X) × Y) :=
  (E ⊗ₖ R).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)

def carry (G : Op (X × X)) (E : Op X) (R : Op (X × Y)) : Op (X × Y) :=
  let H := G ⊗ₖ (1 : Op Y)
  left ((H * join E R * H).submatrix (across X Y X) (across X Y X))

def state (F G : Op (X × X)) (E R : Op X) : Op (X × X) :=
  carry F E (G * (R ⊗ₖ E) * G)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [Fintype X] [Fintype Y] in
theorem reorder (U : Matrix X A ℂ) (R : Op A) (e : Y ≃ X) (f : B ≃ A) :
    (expand U R).submatrix e e = expand (U.submatrix e f) (R.submatrix f f) := by
  rw [expand,expand,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [Fintype X] [Fintype Y] in
theorem join_expand (U : Matrix X A ℂ) (V : Matrix Y B ℂ) (E : Op A) (R : Op (A × B)) :
    join (expand U E) (expand (U ⊗ₖ V) R) =
      expand ((U ⊗ₖ U) ⊗ₖ V) (join E R) := by
  rw [join,← expand_pair,reorder _ _ _ (Equiv.prodAssoc A A B)]
  have h : (U ⊗ₖ (U ⊗ₖ V)).submatrix (Equiv.prodAssoc X X Y) (Equiv.prodAssoc A A B) =
      ((U ⊗ₖ U) ⊗ₖ V) := by
    ext ⟨⟨x,y⟩,z⟩ ⟨⟨a,b⟩,c⟩
    exact (mul_assoc _ _ _).symm
  rw [h,join]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq B] [Fintype Y] in
theorem erase_expand (U : Matrix X A ℂ) (V : Matrix Y B ℂ)
    (hu : Uᴴ * U = 1) (R : Op ((A × A) × B)) :
    left ((expand ((U ⊗ₖ U) ⊗ₖ V) R).submatrix (across X Y X) (across X Y X)) =
      expand (U ⊗ₖ V) (left (R.submatrix (across A B A) (across A B A))) := by
  rw [reorder _ _ _ (across A B A)]
  have h : ((U ⊗ₖ U) ⊗ₖ V).submatrix (across X Y X) (across A B A) =
      ((U ⊗ₖ V) ⊗ₖ U) := by
    ext ⟨⟨x,y⟩,z⟩ ⟨⟨a,b⟩,c⟩
    exact mul_right_comm _ _ _
  rw [h,left_expand _ hu]

omit [DecidableEq X] [DecidableEq A] in
theorem sandwich {U : Matrix X A ℂ} {F : Op X} {G : Op A}
    (h : F * U = U * G) (k : Uᴴ * F = G * Uᴴ) (R : Op A) :
    F * expand U R * F = expand U (G * R * G) := by
  simp only [expand,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc F U _,h,Matrix.mul_assoc,k]

omit [DecidableEq X] in
theorem carry_lift {U : Matrix X A ℂ} (V : Matrix Y B ℂ) (hu : Uᴴ * U = 1)
    {F : Op (X × X)} {G : Op (A × A)}
    (h : F * (U ⊗ₖ U) = (U ⊗ₖ U) * G) (k : (U ⊗ₖ U)ᴴ * F = G * (U ⊗ₖ U)ᴴ)
    (E : Op A) (R : Op (A × B)) :
    carry F (expand U E) (expand (U ⊗ₖ V) R) =
      expand (U ⊗ₖ V) (carry G E R) := by
  have h1 : (F ⊗ₖ (1 : Op Y)) * ((U ⊗ₖ U) ⊗ₖ V) =
      ((U ⊗ₖ U) ⊗ₖ V) * (G ⊗ₖ (1 : Op B)) := by
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,h,Matrix.one_mul,Matrix.mul_one]
  have h2 : ((U ⊗ₖ U) ⊗ₖ V)ᴴ * (F ⊗ₖ (1 : Op Y)) =
      (G ⊗ₖ (1 : Op B)) * ((U ⊗ₖ U) ⊗ₖ V)ᴴ := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
      k,Matrix.one_mul,Matrix.mul_one]
  unfold carry
  dsimp only
  rw [join_expand,sandwich h1 h2,erase_expand U V hu]

namespace Active

open Change

variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] {E : J → Op X}
  (L : Grid E) (h : Sectors E) (j : J)

include h

omit [DecidableEq X] in
theorem fixed (s : Finset L.I) :
    L.gate s * (E j ⊗ₖ E j) = exchange (L.V j) s ∧
    (E j ⊗ₖ E j) * L.gate s = exchange (L.V j) s := by
  unfold Grid.gate
  rw [Matrix.sum_mul,Matrix.mul_sum]
  constructor
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _),(L.fixed j s).2]
    intro i _ hi
    rw [← (L.fixed i s).2,Matrix.mul_assoc,← Matrix.mul_kronecker_mul,
      h.orth _ _ hi,Matrix.zero_kronecker,Matrix.mul_zero]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _),(L.fixed j s).1]
  intro i _ hi
  rw [← (L.fixed i s).1,← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,
    h.orth _ _ hi.symm,Matrix.zero_kronecker,Matrix.zero_mul]

omit [DecidableEq X] in
theorem intertwine (s : Finset L.I) :
    let Z := L.V j ⊗ₖ L.V j
    let G := flipGate (swap (L.T j) s)
    L.gate s * Z = Z * G ∧ Zᴴ * L.gate s = G * Zᴴ := by
  let Z := L.V j ⊗ₖ L.V j
  have hi : Zᴴ * Z = 1 := by
    unfold Z
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,L.iso,
      Matrix.one_kronecker_one]
  have hx : Z * Zᴴ = E j ⊗ₖ E j := by
    unfold Z
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,L.supp]
  have hf := fixed L h j s
  rw [← hx,← Matrix.mul_assoc,Matrix.mul_assoc Z] at hf
  let G := flipGate (swap (L.T j) s)
  have ht : exchange (L.V j) s = Z * G * Zᴴ := rfl
  rw [ht] at hf
  constructor
  · have he := congrArg (· * Z) hf.1
    rw [Matrix.mul_assoc,Matrix.mul_assoc (Z * G),hi,Matrix.mul_one,Matrix.mul_one] at he
    exact he
  have he := congrArg (Zᴴ * ·) hf.2
  rw [← Matrix.mul_assoc,hi,Matrix.one_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,hi,
    Matrix.one_mul] at he
  exact he

theorem lift (s t : Finset L.I) (R : Op (Config (L.T j))) :
    state (L.gate s) (L.gate t) (E j) (expand (L.V j) R) =
    expand (L.V j ⊗ₖ L.V j)
      (state (flipGate (swap (L.T j) s)) (flipGate (swap (L.T j) t)) 1 R) := by
  have hs := intertwine L h j s
  have ht := intertwine L h j t
  have he : E j = expand (L.V j) 1 := by rw [expand,Matrix.mul_one,L.supp]
  unfold state
  rw [he,← expand_pair,sandwich ht.1 ht.2,carry_lift _ (L.iso j) hs.1 hs.2]

end Active

end Slot.Spread

end Holant.Pauli

