import Holant.ResidueIntrinsicMarginal

/-! A full marginal makes the action on its positions faithful. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change.Observation
open Matrix Channel Bundle
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {s : Finset I} {j : I}
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)] [∀ i,DecidableEq (D i)]
  (f : Config D → ℂ) (P : ∀ i, Op (D i))

theorem unfold_selected (A : Bundle D s X) (Q : Op X)
    (atBundle : ∀ x y,Q (A.read x) (A.read y) = ∏ i ∈ s,P i (x i) (y i)) :
    unfoldAt (kron (select P s) *ᵥ f) A (view D sᶜ) rfl =
      Q * unfoldAt f A (view D sᶜ) rfl := by
  let B := view D sᶜ
  let e := A.split B rfl
  have elem (x y : Config D) :
      kron (select P s) x y = if B.read x = B.read y then Q (A.read x) (A.read y) else 0 := by
    rw [restrict_entries,atBundle]
  ext a t
  change (kron (select P s) *ᵥ f) (e.symm (a,t)) = _
  rw [Matrix.mulVec,dotProduct,← e.symm.sum_comp,Fintype.sum_prod_type,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  have split (c : X) (z : Slice D sᶜ) :
      A.read (e.symm (c,z)) = c ∧ B.read (e.symm (c,z)) = z := A.read_split B rfl _ _
  simp only [elem,(split _ _).1,(split _ _).2,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rfl

theorem eigen_scalar (A : Bundle D s X) [DecidableEq X] (Q : Op X)
    (atBundle : ∀ x y,Q (A.read x) (A.read y) = ∏ i ∈ s,P i (x i) (y i))
    (full : (reduced f A).PosDef) {c : ℂ}
    (eigen : kron (select P s) *ᵥ f = c • f) :
    Q = c • 1 := by
  have eq := unfold_selected f P A Q atBundle
  rw [eigen] at eq
  let Z := unfoldAt f A (view D sᶜ) rfl
  have act : Q * Z = c • Z := eq.symm
  apply full.isUnit.mul_left_inj.mp
  change Q * (Z * Zᴴ) = c • (1 : Op X) * (Z * Zᴴ)
  rw [← Matrix.mul_assoc,act,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul]

theorem eigen_single (h : Ready f) (j : I) {c : ℂ}
    (eigen : kron (select P {j}) *ᵥ f = c • f) : P j = c • 1 :=
  eigen_scalar f P (one D j) (P j)
    (fun _ _ => (Finset.prod_singleton _ _).symm) (h.full j) eigen

theorem eigen_word (full : (reduced f (view D s)).PosDef) {c : ℂ}
    (eigen : kron (select P s) *ᵥ f = c • f) :
    kron (fun i : s => P i) = c • 1 := by
  apply eigen_scalar f P (view D s) _ _ full eigen
  intro x y
  exact Finset.prod_attach s (fun i => P i (x i) (y i))

end Holant.Pauli.Change.Observation
