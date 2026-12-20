import Holant.ResidueIntrinsicWordLift

/-! Every minimal dependence supplies a partner on the same incidence
set after specialization. No reconstruction of a complex eigenvalue
from its residue is required for this step. -/
set_option autoImplicit false
set_option maxHeartbeats 670000
noncomputable section
namespace Holant.Pauli.Change
open Matrix Channel Oracle.Chart Oracle.Chart.Intrinsic Quadratic Descent
open scoped Classical MatrixOrder ComplexOrder

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)] [∀ i,DecidableEq (D i)]
  {ν : Place K} {f : Config D → ℂ} {C : ∀ i,Op (D i)}


namespace IntrinsicRow
variable {h : Ready f} (E : ∀ i,Entry ν (C i) (h.Free i))

open Observation Bundle Quadratic.Follows
variable {s : Finset I} {j : I} {A : ∀ i,EndAt D K i}
    (R : Coefficients ν f C)

variable (c : h.Circuit j s)

omit [∀ (i : I), Nonempty (D i)] [(i : I) → DecidableEq (D i)] in
theorem rescale {P Q : ∀ i,Op (D i)} {r : I → ℂ} (nz : ∀ i,r i ≠ 0)
    (rel : Related (k := ℂ) (Weyl.kron P *ᵥ f) (Weyl.kron Q *ᵥ f)) :
    Related (k := ℂ) (Weyl.kron P *ᵥ f)
      (Weyl.kron (fun i => r i • Q i) *ᵥ f) := by
  obtain ⟨d,nd,eq⟩ := rel
  have prod : (∏ i,r i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => nz i
  have kp : Weyl.kron (fun i => r i • Q i) = (∏ i,r i) • Weyl.kron Q := by
    ext a b
    simp only [Weyl.kron,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
  exact ⟨d/(∏ i,r i),div_ne_zero nd prod,by
    rw [kp,Matrix.smul_mulVec,smul_smul,div_mul_cancel₀ _ prod,eq]⟩

variable (test : Tests E f)
include test in
theorem tagged_test (N : Op (D j)) (ok : (E j).Mark N)
    (b : ∀ t : s,(E t).Tag) : Follows f (dualOf f) (kron (tagged (packet E c) N b)) := by
  rw [dual_of_ready h]
  apply test
  intro i
  by_cases hi : i = j
  · subst i
    rw [tagged,Function.update_self]
    exact ok
  rw [tagged,Function.update_of_ne hi,placed]
  by_cases hs : i ∈ s
  · rw [dite_eq_left hs]
    exact ⟨fun _ => ⟨b ⟨i,hs⟩,1,(one_smul _ _).symm⟩,fun n => (n (c.unpaired hs)).elim⟩
  rw [dite_eq_right hs]
  exact (E i).identity

include test c in
theorem partner (a : (E j).Tag) :
    ∃ B : ∀ i,EndAt D K i,(∀ i,i ∉ s → B i = 1) ∧
      (∀ i,i ∈ s → (alphabet E).Line i (B i)) ∧
      Related (k := K) (act R.x j ((alphabet E).U j a)) (Weyl.kron B *ᵥ R.x) := by
  let T := (E j).basis c.free
  obtain ⟨t,nt,eq,_⟩ := (E j).lead c.free a
  let M := t • T.U a
  let N := t⁻¹ • (T.U a)ᴴ
  have cancel : M * N = 1 := by
    rw [show M = _ from rfl,show N = _ from rfl,Matrix.smul_mul,Matrix.mul_smul,
      mul_eq_one_comm.mp (T.unit a),smul_smul,mul_inv_cancel₀ nt,one_smul]
  have ok : (E j).Mark N := by
    obtain ⟨b,z,e⟩ := T.adjoint_onLine a
    exact ⟨fun _ => ⟨b,t⁻¹*z,by dsimp only [N]; rw [e,smul_smul]⟩,fun n => (n c.free).elim⟩
  obtain ⟨b,rel⟩ := transport_of_follows (packet E c) M N c cancel (tagged_test E c test N ok)
  obtain ⟨r,nz,liftB⟩ := lift_set E c b
  have liftA := lift_one E a eq
  have lift := R.transport liftA liftB (rescale nz rel)
    (live_word E R _) (live_word E R _)
  refine ⟨face E (onSet E b),?_,?_,?_⟩
  · intro i hi
    rw [face,rep,onSet,dite_eq_right hi,(E i).unit,Matrix.map_one _ (map_zero _) (map_one _)]
  · exact fun i _ => ⟨onSet E b i,1,one_ne_zero,(one_smul _ _).symm⟩
  change Related (k := K) (Weyl.kron (Intrinsic.single j ((alphabet E).U j a)) *ᵥ R.x) _
  rw [← face_one E]
  exact lift

end IntrinsicRow

end Holant.Pauli.Change
