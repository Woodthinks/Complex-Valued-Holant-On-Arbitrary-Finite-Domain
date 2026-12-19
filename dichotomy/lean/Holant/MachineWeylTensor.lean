import Holant.MachineWeylSound
import Holant.MachineWeylOpposite

/-!
# Arbitrary products of Pauli coordinates

Each slot has its own data space, group and collection of labels.
The incidence set is a dependent finite product. An eigenline test
on the original product lines is enough for every accepted family of
local frames, including the empty product and one-dimensional slots.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Weyl
open Matrix Quadratic

variable {I k : Type} [Fintype I] [Field k]
  {A D T G B L : I → Type}

def kron (U : ∀ i, Matrix (A i) (D i) k) : Matrix (∀ i, A i) (∀ i, D i) k :=
  Matrix.of fun x y => ∏ i, U i (x i) (y i)

theorem kron_mul [DecidableEq I] [∀ i, Fintype (D i)]
    (U : ∀ i, Matrix (A i) (D i) k) (V : ∀ i, Matrix (D i) (T i) k) :
    kron U * kron V = kron (fun i => U i * V i) := by
  ext x y
  simp only [kron,Matrix.of_apply,Matrix.mul_apply,Fintype.prod_sum,Finset.prod_mul_distrib]

theorem kron_one [∀ i, DecidableEq (D i)] :
    kron (fun i => (1 : Matrix (D i) (D i) k)) = 1 := by
  ext x y
  simp only [kron,Matrix.of_apply,Matrix.one_apply,Finset.prod_ite_zero,
    Finset.mem_univ,true_implies,Finset.prod_const_one,funext_iff]

variable [DecidableEq I] [∀ i, AddCommGroup (G i)] [∀ i, AddCommGroup (B i)]

def joint (P : ∀ i, Characters (G i) (B i) k) :
    Characters (∀ i, G i) (∀ i, B i) k where
  val b x := ∏ i, (P i).val (b i) (x i)
  nz _ _ := Finset.prod_ne_zero_iff.mpr fun i _ => (P i).nz _ _
  add b x y := by simp only [Pi.add_apply,Characters.add,Finset.prod_mul_distrib]
  left b c x := by simp only [Pi.add_apply,Characters.left,Finset.prod_mul_distrib]
  separates x h := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    obtain ⟨b,hb⟩ := (P i).separates _ hi
    refine ⟨Pi.single i b,?_⟩
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _),Pi.single_eq_same]
    · exact hb
    exact fun j _ ne => by rw [Pi.single_eq_of_ne ne,Characters.zero_left]

variable [∀ i, Fintype (D i)] [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)]

omit [∀ i, Fintype (G i)] in
theorem joint_action (P : ∀ i, Characters (G i) (B i) k)
    (a : ∀ i, G i) (b : ∀ i, B i) :
    (joint P).action a b = kron (fun i => (P i).action (a i) (b i)) := by
  ext x y
  simp only [kron,Matrix.of_apply,Characters.action,Characters.line,joint,Bool.false_eq_true,
    ↓reduceIte,Finset.prod_ite_zero,Finset.mem_univ,true_implies,funext_iff,Pi.add_apply]

def ProductTest (Q : ∀ i, L i → Matrix (D i × D i) (D i × D i) k)
    (x y : (∀ i, D i) → k) :=
  ∀ M : ∀ i, Matrix (D i) (D i) k,
    (∀ i, ∃ j, Q i j *ᵥ flat (M i) = flat (M i)) → Follows x y (kron M)

variable [∀ i, DecidableEq (D i)]
  {Q : ∀ i, L i → Matrix (D i × D i) (D i × D i) k}
  {U : ∀ i, Matrix (D i) (G i) k} {V : ∀ i, Matrix (G i) (D i) k}
  {P : ∀ i, Characters (G i) (B i) k} {x y : (∀ i, D i) → k}

theorem product_eigen (h : ∀ i, Coordinates (Q i) (U i) (V i) (P i))
    (s : ProductTest Q x y) :
    (joint P).Eigenlines (kron V *ᵥ x) (y ᵥ* kron U) := by
  apply ((joint P).follows _ _).mpr
  intro a b
  have e : kron V * kron U = 1 := by
    rw [kron_mul]
    simp only [fun i => (h i).inverse,kron_one]
  apply Follows.chart _ _ e
  rw [joint_action,kron_mul,kron_mul]
  exact s _ (fun i => (h i).line _ _)

theorem product_pair [∀ i, Fintype (B i)]
    (h : ∀ i, Coordinates (Q i) (U i) (V i) (P i))
    (s : ProductTest Q x y) (norm : y ⬝ᵥ x = 1)
    (hb : ∀ i, (Fintype.card (B i) : k) ≠ 0) :
    let v := kron V *ᵥ x
    let w := y ᵥ* kron U
    (∑ g, w g * v g) = 1 ∧ (joint P).Eigenlines v w ∧ Paired v w := by
  have e : kron U * kron V = 1 := by
    rw [kron_mul]
    simp only [fun i => (h i).forward,kron_one]
  have z : (y ᵥ* kron U) ⬝ᵥ (kron V *ᵥ x) = 1 := by
    rw [← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,e,Matrix.one_mulVec,norm]
  have j := product_eigen h s
  have q : (Fintype.card (∀ i, B i) : k) ≠ 0 := by
    rw [Fintype.card_pi,Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hb i
  exact ⟨z,j,j.paired z q⟩

end Holant.Oracle.Chart.Weyl
