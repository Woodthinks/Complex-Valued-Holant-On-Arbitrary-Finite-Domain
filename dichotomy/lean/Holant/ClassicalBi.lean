import Holant.ClassicalDisplay

/-!
# Two classical registers

Products and adjoints operate pointwise. Multiplying by the inverse
rank function before taking a partial trace realizes the counting sum
on labels, including labels represented by higher-rank projections.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Display

open Conditional

variable {A B I J : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
  {E : I → Op A} {F : J → Op B}

def prod (E : I → Op A) (F : J → Op B) (p : I × J) := E p.1 ⊗ₖ F p.2

omit [Fintype I] [Fintype J] in
theorem prod_sectors (h : Sectors E) (k : Sectors F) : Sectors (prod E F) where
  adj p := by rw [prod,Matrix.conjTranspose_kronecker,h.adj,k.adj]
  idem p := by rw [prod,← Matrix.mul_kronecker_mul,h.idem,k.idem]
  orth p q hpq := by
    rw [prod,prod,← Matrix.mul_kronecker_mul]
    by_cases he : p.1 = q.1
    · rw [k.orth _ _ (fun hj => hpq (Prod.ext he hj)),Matrix.kronecker_zero]
    rw [h.orth _ _ he,Matrix.zero_kronecker]
  live p := Register.kronecker_ne (h.live _) (k.live _)

omit [Fintype A] [Fintype B] in
theorem prod_diag (E : I → Op A) (F : J → Op B) (w : I → J → ℂ) :
    diag (prod E F) (fun p => w p.1 p.2) = Reader.controlled E F w := by
  rw [diag,Fintype.sum_prod_type]
  rfl

omit [Fintype A] [Fintype B] in
theorem as_control (E : I → Op A) (F : J → Op B) (w : I → J → ℂ) :
    Reader.controlled E F w = Register.control E (fun i => diag F (w i)) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Reader.controlled,Register.control,diag,Matrix.sum_apply,Matrix.smul_apply,
    Matrix.kronecker_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]

omit [Fintype A] [Fintype B] in
theorem separate (E : I → Op A) (F : J → Op B) (f : I → ℂ) (g : J → ℂ) :
    diag E f ⊗ₖ diag F g = Reader.controlled E F (fun i j => f i * g j) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Reader.controlled,diag,Matrix.sum_apply,Matrix.smul_apply,Matrix.kronecker_apply,
    smul_eq_mul,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem controlled_mul (h : Sectors E) (k : Sectors F) (w z : I → J → ℂ) :
    Reader.controlled E F w * Reader.controlled E F z =
      Reader.controlled E F (fun i j => w i j * z i j) := by
  rw [← prod_diag,← prod_diag,← prod_diag,diag_mul (prod_sectors h k)]

theorem controlled_adj (h : Sectors E) (k : Sectors F) (w : I → J → ℂ) :
    (Reader.controlled E F w)ᴴ =
      Reader.controlled E F (fun i j => star (w i j)) := by
  rw [← prod_diag,← prod_diag,diag_adj (prod_sectors h k)]

omit [Fintype A] in
theorem sum_right (E : I → Op A) (k : Sectors F) (w : I → J → ℂ) :
    Channel.left (Reader.controlled E F (fun i j => w i j * (trace (F j))⁻¹)) =
      diag E (fun i => ∑ j, w i j) := by
  rw [Reader.controlled,left_sum,diag]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [left_sum,Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [left_smul,left_tensor,smul_smul,mul_assoc,inv_mul_cancel₀ (k.strict j).ne',mul_one]

variable [DecidableEq A] [DecidableEq B] {C D : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Bundle C} {S : Set (Gate G D)}
  {P : Placement C D A} {Q : Placement C D B} {w : I → J → ℂ}

theorem count (H : Physical S) (h : Code S P E) (k : Code S Q F)
    (g : (P.pair Q).Allows S (Reader.controlled E F w)) :
    P.Allows S (diag E (fun i => ∑ j, w i j)) := by
  have hr := g.mul ((h.one H).pair (k.correct H))
  rw [separate,controlled_mul h.sectors k.sectors] at hr
  simp only [one_mul] at hr
  rw [← sum_right E k.sectors]
  exact hr.left

end Display

end Holant.Pauli

