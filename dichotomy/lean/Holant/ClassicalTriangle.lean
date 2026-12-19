import Holant.ClassicalTested

/-!
# The triangle contraction for the incidence tensor

Use a triangle of straight evaluation pairs. Three sector projections
act on its vertices, the middle projection on the dual wire. Its
squared projected length is exactly the multiplication incidence.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker

namespace Triangle

variable {X U I : Type} [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]
  [Fintype I] [DecidableEq I] [Zero I]

abbrev Slots (X : Type) := ((X × X) × (X × X)) × (X × X)

def legs (r : (X × X) × X) : Slots X :=
  (((r.2,r.1.1),(r.2,r.1.2)),(r.1.1,r.1.2))

def ket (X : Type) [Fintype X] [DecidableEq X] : Slots X → ℂ :=
  ∑ r : (X × X) × X, Pi.single (legs r) 1

def state (X : Type) [Fintype X] [DecidableEq X] := vecMulVec (ket X) (star (ket X))

omit [Fintype X] [DecidableEq X] in
theorem injective : Function.Injective (legs (X := X)) := by
  rintro ⟨⟨d,n⟩,m⟩ ⟨⟨a,b⟩,c⟩ h
  simp only [legs,Prod.mk.injEq] at h
  exact Prod.ext (Prod.ext h.2.1 h.2.2) h.1.1.1

def delta (i j : X) : ℂ := if i = j then 1 else 0

omit [Fintype X] in
theorem delta_star (i j : X) : star (delta i j) = delta i j := by simp [delta]

theorem ket_entry (m d r n a b : X) :
    ket X (((m,d),(r,n)),(a,b)) = delta m r * delta d a * delta n b := by
  unfold ket
  rw [Finset.sum_apply,Finset.sum_eq_single ((d,n),m)]
  · by_cases hm : m = r <;> by_cases hd : d = a <;> by_cases hn : n = b <;>
      simp [Pi.single_apply,legs,delta,hm,hd,hn,Ne.symm]
  · rintro ⟨⟨x,y⟩,z⟩ _ hn
    apply Pi.single_eq_of_ne
    intro he
    simp only [legs,Prod.mk.injEq] at he
    exact hn (Prod.ext (Prod.ext he.1.1.2.symm he.1.2.2.symm) he.1.1.1.symm)
  exact fun he => (he (Finset.mem_univ _)).elim

omit [DecidableEq U] in
theorem projected (P : Op U) (h : Pᴴ * P = P) (v : U → ℂ) :
    trace (P * vecMulVec v (star v)) =
      ∑ i, (Complex.normSq ((P *ᵥ v) i) : ℂ) := by
  rw [Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm]
  conv_lhs => rw [← h,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.star_mulVec,dotProduct_comm]
  simp only [dotProduct,Pi.star_apply,Complex.star_def,Complex.mul_conj]

theorem project_unit (P : Op (X × X)) (i p : X × X) :
    matrixProject P (Splitting.unit i) p.1 p.2 = P p i := by
  have he : flatten (Splitting.unit i) = Pi.single i 1 := by
    ext ⟨x,y⟩
    change Matrix.single i.1 i.2 (1 : ℂ) x y = _
    obtain ⟨a,b⟩ := i
    simp [Matrix.single_apply,Pi.single_apply,ite_and,eq_comm]
  have hx := project_vector P (Splitting.unit i)
  rw [he,Matrix.mulVec_single_one] at hx
  exact congrFun hx p

variable {E : I → Op (X × X)} (h : Register.Resolution E)
    (Q : Splitting X I) (he : ∀ i, Q.proj i = matrixProject (E i))

def cell (E : I → Op (X × X)) (s t u : I) : Op (Slots X) :=
  (E s ⊗ₖ (E t)ᵀ) ⊗ₖ E u

include h in
omit [Zero I] [DecidableEq I] in
theorem cell_square (s t u : I) : (cell E s t u)ᴴ * cell E s t u = cell E s t u := by
  have ht : ((E t)ᵀ)ᴴ = (E t)ᵀ := by
    ext i j
    exact congrArg (fun A : Op (X × X) => A j i) (h.adj t)
  simp only [cell,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,ht,h.adj,
    ← Matrix.transpose_mul,h.idem]

include h he in
omit [DecidableEq I] in
theorem evaluate (s t u : I) (i j k : X × X) :
    (cell E s t u *ᵥ ket X) ((i,j),k) = Q.component s t u i j k.1 k.2 := by
  have hc (p : X × X) : star (E s p i) = E s i p :=
    congrArg (fun A : Op (X × X) => A i p) (h.adj s)
  have hm (M : Op X) : matrixProject (E u) M k.1 k.2 = (E u *ᵥ flatten M) k := rfl
  have hu (P : Op (X × X)) (v : X × X) (x y : X) :
      matrixProject P (Splitting.unit v) x y = P (x,y) v := project_unit P v (x,y)
  have flat (M : Op X) (z : X × X) : flatten M z = M z.1 z.2 := rfl
  rw [ket,Matrix.mulVec_sum,Splitting.component,he,he,he,hm,Matrix.mulVec,dotProduct]
  simp only [Finset.sum_apply,Matrix.mulVec_single_one,Matrix.col_apply,legs,cell,
    Matrix.kronecker_apply,Fintype.sum_prod_type,flat,Matrix.mul_apply,Matrix.conjTranspose_apply,
    hu,hc,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by rw [Matrix.transpose_apply,mul_comm]

include h he in
omit [DecidableEq I] in
theorem weight (s t u : I) :
    trace (cell E s t u * state X) = Q.weight s t u := by
  rw [state,projected _ (cell_square h s t u),Splitting.weight,Splitting.incidence,
    Complex.ofReal_sum]
  exact Fintype.sum_equiv (Equiv.prodAssoc _ _ _) _ _
    (fun ⟨⟨i,j⟩,k⟩ => by rw [evaluate h Q he]; rfl)


end Triangle

end Holant.Pauli

