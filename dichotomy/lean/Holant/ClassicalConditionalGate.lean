import Holant.ClassicalReleaseTest

/-!
# Physical operations with a repeated register

The placement identities keep a single control wire after a product
or tensor product. Reusing the equality gate makes a second copy of
the label for the two-sided channel test.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Conditional

open Register Mixing

variable {C D A B X Y I : Type}
  {P : Placement C D A} {Q : Placement C D X} {T : Placement C D Y}

theorem same (P : Placement C D A) : Placement.Order P P (Equiv.refl _) :=
  ⟨fun _ => Equiv.refl _,fun _ _ => rfl⟩

theorem swap (P : Placement C D A) (Q : Placement C D X) :
    Placement.Order (P.pair Q) (Q.pair P) (Equiv.prodComm _ _) :=
  ⟨fun _ => Equiv.sumComm _ _,fun _ _ => rfl⟩

theorem assoc (P : Placement C D A) (Q : Placement C D X) (T : Placement C D Y) :
    Placement.Order ((P.pair Q).pair T) (P.pair (Q.pair T)) (Equiv.prodAssoc _ _ _) :=
  ⟨fun _ => (Equiv.sumAssoc _ _ _).symm,fun _ _ => rfl⟩

theorem interleave (P : Placement C D A) (Q : Placement C D X)
    (T : Placement C D B) (U : Placement C D Y) :
    Placement.Order ((P.pair Q).pair (T.pair U)) ((P.pair T).pair (Q.pair U))
      (weave A X B Y) :=
  (((assoc (P.pair Q) T U).inverse).seq
      ((((assoc P Q T).seq ((same P).parallel (swap Q T))).seq
        (assoc P T Q).inverse).parallel (same U))).seq (assoc (P.pair T) Q U)

variable [Fintype I] {E : I → Op A} {M : I → Op X} {N : I → Op Y}

theorem Sectors.mul [Fintype A] [Fintype X] (h : Sectors E) (M N : I → Op X) :
    Register.control E M * Register.control E N = Register.control E (fun i => M i * N i) := by
  rw [Register.control,Register.control,Register.control,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [← Matrix.mul_kronecker_mul,h.idem]
  intro j _ hji
  rw [← Matrix.mul_kronecker_mul,h.orth _ _ hji.symm,Matrix.zero_kronecker]

theorem raised (L : Op Y) :
    Register.control E (fun i => M i ⊗ₖ L) =
      (Register.control E M ⊗ₖ L).submatrix (Equiv.prodAssoc A X Y).symm (Equiv.prodAssoc A X Y).symm := by
  ext ⟨a,x,y⟩ ⟨b,u,v⟩
  simp only [Register.control,Matrix.submatrix_apply,Equiv.prodAssoc_symm_apply,Matrix.sum_apply,
    Matrix.kronecker_apply,Finset.sum_mul,mul_assoc]

theorem reversed (L : Op X) :
    Register.control E (fun i => L ⊗ₖ N i) =
      (Register.control E (fun i => N i ⊗ₖ L)).submatrix
        ((Equiv.refl A).prodCongr (Equiv.prodComm X Y))
        ((Equiv.refl A).prodCongr (Equiv.prodComm X Y)) := by
  ext ⟨a,x,y⟩ ⟨b,u,v⟩
  simp only [Register.control,Matrix.submatrix_apply,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply,
    Equiv.prodComm_apply,Prod.swap_prod_mk,Matrix.sum_apply,Matrix.kronecker_apply,mul_comm]

theorem duplicated {F : I → Op B} {R : I → Op (X × Y)} :
    direct E F R =
      (Register.control E (fun i => F i ⊗ₖ R i)).submatrix
        ((weave A X B Y).trans (Equiv.prodAssoc A B (X × Y)))
        ((weave A X B Y).trans (Equiv.prodAssoc A B (X × Y))) := by
  ext ⟨⟨a,x⟩,⟨b,y⟩⟩ ⟨⟨c,t⟩,⟨d,u⟩⟩
  simp only [direct,Register.control,Matrix.sum_apply,Matrix.submatrix_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact mul_assoc (E i a c) (F i b d) (R i (x,y) (t,u))

variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype A] [Fintype X] [Fintype Y] [DecidableEq A] [DecidableEq X] [DecidableEq Y]

omit [DecidableEq A] in
theorem fiber (H : Physical S) (h : Sectors E)
    (hu : (P.pair Q).Allows S (Register.control E M))
    (hv : (P.pair T).Allows S (Register.control E N)) :
    (P.pair (Q.pair T)).Allows S (Register.control E (fun i => M i ⊗ₖ N i)) := by
  have h1 : Q.Allows S 1 := Placement.allows_one H.identity H.ports
  have h2 : T.Allows S 1 := Placement.allows_one H.identity H.ports
  have hx : (P.pair (Q.pair T)).Allows S (Register.control E (fun i => M i ⊗ₖ (1 : Op Y))) := by
    rw [raised]
    exact (assoc P Q T).inverse.move (hu.pair h2)
  have hy : (P.pair (Q.pair T)).Allows S (Register.control E (fun i => (1 : Op X) ⊗ₖ N i)) := by
    rw [reversed,raised]
    exact ((same P).parallel (swap Q T)).move ((assoc P T Q).inverse.move (hv.pair h1))
  have he := hx.mul hy
  simp only [h.mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one] at he
  exact he

theorem positive (H : Physical S) (h : Sectors E) {R : I → Op (X × Y)}
    (hc : (P.pair P).Allows S (Register.control E E))
    (hg : (P.pair (Q.pair T)).Allows S (Register.control E R))
    (hr : ∀ i, (R i).PosSemidef) (i : I) : Reader.Pass (R i) := by
  apply pass h h hr _ i
  apply H.positive (P.pair Q) (P.pair T)
  rw [duplicated]
  exact ((interleave P Q P T).seq (assoc P P (Q.pair T))).move (fiber H h hc hg)

end Conditional

end Holant.Pauli

