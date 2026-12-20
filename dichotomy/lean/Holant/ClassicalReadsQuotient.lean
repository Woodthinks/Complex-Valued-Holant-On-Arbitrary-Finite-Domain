import Holant.ClassicalProbes
import Holant.ClassicalBi

/-! A physical read descends through a surjective line naming when the
second label is constant on each naming fibre. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Display.Reads
open Matrix Channel Cook.Directed Conditional
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D A X Y K I J : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype A] [DecidableEq A]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype K] [Fintype I] [Fintype J]
  {G : Bundle C} {S : Set (Gate G D)}
  {P : Placement C D A} {Q : Placement C D X} {R : Placement C D Y}
  {U : K → Op A} {V : I → Op X} {F : J → Op Y}
  (H : Physical S) (source : Code S P U) (line : Code S Q V) (block : Code S R F)
  (x : K → I) (y : K → J) (tag : I → J)

omit [DecidableEq A] in
include H source line block in
theorem factor_surjective (readLine : Reads S P U Q V x) (readBlock : Reads S P U R F y)
    (surjective : Function.Surjective x) (aligned : ∀ k,y k = tag (x k)) :
    Reads S Q V R F tag := by
  let T (i : I) := V i ⊗ₖ F (tag i)
  have sectors : Sectors T := {
    adj i := by simp only [T,Matrix.conjTranspose_kronecker,line.sectors.adj,block.sectors.adj]
    idem i := by simp only [T,← Matrix.mul_kronecker_mul,line.sectors.idem,block.sectors.idem]
    orth i j ne := by
      simp only [T,← Matrix.mul_kronecker_mul,line.sectors.orth i j ne,Matrix.zero_kronecker]
    live i := Register.kronecker_ne (line.sectors.live i) (block.sectors.live (tag i)) }
  let weight (i : I) := ∑ k : {k // x k = i},trace (U k.val)
  have positive (i : I) : 0 < weight i := by
    obtain ⟨k,hk⟩ := surjective i
    exact Finset.sum_pos' (fun k _ => (source.sectors.strict k.val).le)
      ⟨⟨k,hk⟩,Finset.mem_univ _,source.sectors.strict k⟩
  have joint := readLine.pair H source readBlock
  unfold Reads at joint
  have released := allows_right joint
  have regroup : (∑ k,trace (U k) • T (x k)) = diag T weight := by
    rw [diag,← Fintype.sum_fiberwise x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show weight i = ∑ k : {k // x k = i},trace (U k.val) from rfl,Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg (fun a => trace (U k.val) • T a) k.property
  have weighted : (Q.pair R).Allows S (diag T weight) := by
    have eq : Channel.right (Register.control U (fun k => prod V F (x k,y k))) =
        ∑ k,trace (U k) • T (x k) := by
      simp [Register.control,right_sum,right_tensor,prod,T,aligned]
    rw [eq,regroup] at released
    exact released
  have power := H.supported_power (diag_pos sectors (fun i => (positive i).le)) weighted 0
  rw [diag_zero sectors positive,diag_one] at power
  exact power

end Holant.Pauli.Display.Reads
