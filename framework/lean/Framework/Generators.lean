import Framework.FourTransfer
import Framework.FieldOutputs

/-! Projective growth is independent of the high-arity menu. Its witness is the diagonal step with eigenvalue ratio two. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
noncomputable section
namespace Holant.Framework.Examples
open BinaryCode Structure Matrix

variable {c : Kind} {r : Row} {M : Mat}

def lift (a : (Fin 2 → K) → ℕ) : Mat :=
  Matrix.of fun i j => (a ![i.1,j.1] : ℂ)*(if i.2=j.2 then 1 else 0)

theorem step_mem (r : Row) (c : Kind) : lift (first r) ∈ ordinary (lang r c) := by
  apply input_binary (lang r c) (0:Fin 4) _ finTwoEquiv
  intro x
  change ((first r (Prod.fst ∘ x ∘ finTwoEquiv):ℂ)*↑(equal2 (Prod.snd ∘ x ∘ finTwoEquiv)))=_
  have e : Prod.fst ∘ x ∘ finTwoEquiv = ![(x false).1,(x true).1] := by
    funext i;fin_cases i <;> rfl
  rw [e]
  simp [lift,equal2,show finTwoEquiv 0=false by rfl,show finTwoEquiv 1=true by rfl]

theorem pin_mem (r : Row) (c : Kind) : lift (pin r) ∈ ordinary (lang r c) := by
  apply input_binary (lang r c) (1:Fin 4) _ finTwoEquiv
  intro x
  change ((pin r (Prod.fst ∘ x ∘ finTwoEquiv):ℂ)*↑(equal2 (Prod.snd ∘ x ∘ finTwoEquiv)))=_
  simp [lift,pin,equal2,show finTwoEquiv 0=false by rfl,show finTwoEquiv 1=true by rfl]

def step (i : D) : ℂ := if i.1=0 then 2 else 1

theorem growth_step (g : growth r=true) : lift (first r)=diagonal step := by
  ext i j
  simp only [lift,of_apply,first,g,step,Matrix.diagonal_apply,Prod.ext_iff]
  simp
  split_ifs <;> simp_all

theorem powers : Function.Injective fun n : ℕ => scalarOrbit (diagonal step ^ n) := by
  intro a b t
  obtain ⟨z,_,h⟩ := scalarOrbit_eq_iff.mp t
  rw [diagonal_pow,diagonal_pow] at h
  have p := Matrix.ext_iff.mpr h (1,0) (1,0)
  simp [step] at p
  have q := Matrix.ext_iff.mpr h (0,0) (0,0)
  simp [p,step] at q
  exact Nat.pow_right_injective (a := 2) (by decide) (by exact_mod_cast q)

theorem infinite_classes (c : Kind) (g : growth r=true) :
    (ordinaryClasses (lang r c)).Infinite := by
  have l := step_mem r c
  rw [growth_step g] at l
  have h : IsUnit (diagonal step) := by
    rw [isUnit_diagonal,Pi.isUnit_iff]
    intro i
    simp only [step]
    split <;> norm_num
  apply (Set.infinite_range_of_injective powers).mono
  rintro _ ⟨n,rfl⟩
  exact ⟨_,mem_invertibleOrdinary_iff.mpr
    ⟨(ordinaryMonoid (lang r c)).pow_mem l _,h.pow n⟩,rfl⟩

theorem scalar_form (g : growth r=false) (h : M ∈ invertibleOrdinary (lang r c)) :
    scalarOrbit (1:Mat)=scalarOrbit M := by
  have a := rule h.1 (mem_invertibleOrdinary_iff.mp h).2.ne_zero
  have f := (mem_invertibleOrdinary_iff.mp h).2
  rw [diagonals h,isUnit_diagonal,Pi.isUnit_iff] at f
  have n (i) : M i i ≠ 0 := (f i).ne_zero
  refine scalarOrbit_eq_iff.mpr ⟨_,n (0,0),?_⟩
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul,one_apply]
  by_cases e : i=j
  · subst j; rw [ite_eq_left rfl,mul_one];exact a.flat g _ _ _ _ (n _) (n _)
  rw [ite_eq_right e,mul_zero,diagonals h,diagonal_apply_ne _ e]

theorem finite_classes (c : Kind) (g : growth r=false) :
    (ordinaryClasses (lang r c)).Finite := by
  apply (Set.finite_singleton (scalarOrbit (1:Mat))).subset
  rintro _ ⟨M,h,rfl⟩
  exact (scalar_form g h).symm

end Holant.Framework.Examples
