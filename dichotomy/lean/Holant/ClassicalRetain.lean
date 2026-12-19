import Holant.ClassicalCenterOrder

/-!
# Retaining all classical labels on the opposite side of a cut

The joint state is a permutation of a controlled gate. An arbitrary
slice is a sum of branch slices. A diagonal extraction on the retained
control can read any one branch, with the positive register multiplicity.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Center

open Conditional

variable {A X Y I : Type}

def rotate (A X Y : Type) : (X × (A × Y)) ≃ (A × (X × Y)) :=
  ((Equiv.prodAssoc X A Y).symm.trans
    ((Equiv.prodComm X A).prodCongr (Equiv.refl Y))).trans (Equiv.prodAssoc A X Y)

def retain [Fintype I] (E : I → Op A) (R : I → Op (X × Y)) :=
  (Register.control E R).submatrix (rotate A X Y) (rotate A X Y)

theorem order {C D : Type} (P : Placement C D A) (Q : Placement C D X) (T : Placement C D Y) :
    Placement.Order (Q.pair (P.pair T)) (P.pair (Q.pair T)) (rotate A X Y) :=
  ((assoc Q P T).inverse.seq ((swap Q P).parallel (same T))).seq (assoc P Q T)

variable [Fintype I] [Fintype A] [Fintype X] [Fintype Y]
  {E : I → Op A} {R : I → Op (X × Y)}

theorem positive_retain (h : Sectors E) (hr : ∀ i, (R i).PosSemidef) :
    (retain E R).PosSemidef :=
  (h.positive_control hr).submatrix _

def reduce (P : Op A) (D : Op (A × Y)) : Op Y :=
  Matrix.of fun a b => ∑ t, ∑ s, P s t * D (s,a) (t,b)

omit [Fintype X] in
theorem retained_slices (D : Op (A × Y)) :
    contraction (retain E R) D =
      ∑ i, contraction (R i) (reduce (E i) D) := by
  ext x y
  have he (u v : X) (s t : A) (a b : Y) :
      retain E R (u,s,a) (v,t,b) = ∑ i, E i s t * R i (u,a) (v,b) := by
    change Register.control E R (s,u,a) (t,v,b) = _
    simp only [Register.control,Matrix.sum_apply,Matrix.kronecker_apply]
  let e : ((A × Y) × (A × Y) × I) ≃ (I × Y × Y × A × A) :=
    { toFun := fun p => (p.2.2,p.1.2,p.2.1.2,p.1.1,p.2.1.1)
      invFun := fun p => ((p.2.2.2.1,p.2.1),(p.2.2.2.2,p.2.2.1),p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let g : I × Y × Y × A × A → ℂ := fun ⟨i,b,a,t,s⟩ => R i (x,a) (y,b) * (E i s t * D (s,a) (t,b))
  calc
    _ = ∑ p : (A × Y) × (A × Y) × I, g (e p) := by
      simp only [contraction,Matrix.of_apply,Fintype.sum_prod_type,he,Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun i _ => ?_
      change _ = R i (x,a) (y,b) * (E i s t * D (s,a) (t,b))
      ring
    _ = ∑ p, g p := e.sum_comp g
    _ = _ := by
      simp only [contraction,Matrix.of_apply,Fintype.sum_prod_type,Matrix.sum_apply,reduce,
        Finset.mul_sum,g]

omit [Fintype I] [Fintype X] [Fintype Y] in
theorem reduce_tensor (P Q : Op A) (D : Op Y) :
    reduce P (Q ⊗ₖ D) = trace (Pᵀ * Q) • D := by
  ext a b
  simp only [reduce,Matrix.of_apply,Matrix.kronecker_apply,trace,Matrix.diag_apply,
    Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]

omit [Fintype X] in
theorem selected (h : Sectors E) (i : I) (D : Op Y) :
    contraction (retain E R) ((E i)ᵀ ⊗ₖ D) = trace (E i) • contraction (R i) D := by
  rw [retained_slices,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [reduce_tensor,← Matrix.transpose_mul,h.idem,Matrix.trace_transpose]
    ext x y
    simp only [contraction,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]
  intro j _ hji
  rw [reduce_tensor,← Matrix.transpose_mul,h.orth _ _ hji.symm,Matrix.transpose_zero,
    Matrix.trace_zero,zero_smul]
  ext x y
  simp [contraction]

omit [Fintype X] in
theorem left_retain : Channel.left (retain E R) =
    ∑ i, trace (E i) • Channel.left (R i) := by
  ext x y
  change (∑ z : A × Y, Register.control E R (z.1,x,z.2) (z.1,y,z.2)) = _
  simp only [Register.control,Matrix.sum_apply,Matrix.kronecker_apply,Channel.left,Matrix.of_apply,
    Matrix.smul_apply,smul_eq_mul,trace,Matrix.diag_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.sum_prod_type,Finset.sum_comm]

end Center

end Holant.Pauli

