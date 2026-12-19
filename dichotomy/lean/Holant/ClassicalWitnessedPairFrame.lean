import Holant.ClassicalFiniteRegistered
import Holant.ClassicalPairMass
import Holant.MachinePurePauli

/-! The tensor frame on a two-position subset applies the two unitary
frames to a paired coefficient matrix in their physical order. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Pauli.FiniteForm

open Matrix Holant.Channel Gauge Change Bundle
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] [∀ i,Nonempty (D i)]
  {i j : I} (hne : i ≠ j)

abbrev pairFirst (i j : I) : (↑({i,j} : Finset I) : Type) := ⟨i,Finset.mem_insert_self _ _⟩
abbrev pairSecond (i j : I) : (↑({i,j} : Finset I) : Type) := ⟨j,Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

omit [Fintype I] in
theorem pairSlots : (Finset.univ : Finset (↑({i,j} : Finset I) : Type)) = {pairFirst i j,pairSecond i j} := by
  ext k
  simp only [Finset.mem_univ,true_iff,Finset.mem_insert,Finset.mem_singleton]
  rcases Finset.mem_insert.mp k.property with e|e
  · exact Or.inl (Subtype.ext e)
  exact Or.inr (Subtype.ext (Finset.mem_singleton.mp e))

def pairCoords (hne : i ≠ j) : Slice D ({i,j} : Finset I) ≃ D i × D j :=
  (view D {i,j}).equiv ((one D j).add i (by simpa using hne))

omit [Fintype I] [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] in
theorem pairCoords_apply (x : Slice D ({i,j} : Finset I)) :
    pairCoords (D := D) hne x = (x (pairFirst i j),x (pairSecond i j)) := by
  obtain ⟨a,rfl⟩ := (view D {i,j}).onto x
  exact (view D {i,j}).equiv_read ((one D j).add i (by simpa using hne)) a

omit [Fintype I] in
include hne in
theorem pairedFrame_entry
    (F : ∀ a : (↑({i,j} : Finset I) : Type), Rot (D a)) (T : Matrix (D i) (D j) ℂ)
    (x : Slice D ({i,j} : Finset I)) :
    (frame F *ᵥ (fun y => T (y (pairFirst i j)) (y (pairSecond i j)))) x =
      ((F (pairFirst i j)).val * T * (F (pairSecond i j)).valᵀ) (x (pairFirst i j)) (x (pairSecond i j)) := by
  let e := pairCoords (D := D) hne
  have entry (y : Slice D ({i,j} : Finset I)) :
      frame F x y = (F (pairFirst i j)).val (x (pairFirst i j)) (y (pairFirst i j)) *
        (F (pairSecond i j)).val (x (pairSecond i j)) (y (pairSecond i j)) := by
    change (∏ a, (F a).val (x a) (y a)) = _
    rw [pairSlots,Finset.prod_pair (fun h => hne (congrArg Subtype.val h))]
  rw [Matrix.mulVec, dotProduct]
  simp only [entry]
  let a := pairFirst i j
  let b := pairSecond i j
  let p := x a
  let q := x b
  let U := (F a).val
  let V := (F b).val
  have he : (∑ y : Slice D ({i,j} : Finset I), (U p (y a) * V q (y b)) * T (y a) (y b)) =
      ∑ z : D i × D j, (U p z.1 * V q z.2) * T z.1 z.2 := by
    apply Fintype.sum_equiv e
    intro y
    rw [show e y = (y a,y b) from pairCoords_apply hne y]
  rw [he,Fintype.sum_prod_type,Matrix.mul_apply]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
  ring

end Holant.Pauli.FiniteForm

namespace Holant.Pauli.FiniteForm

open Matrix Holant.Channel Gauge Change Bundle
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] [∀ i,Nonempty (D i)]
  {i j : I} {f : Config D → ℂ} (hr : Change.Ready f) (Q : Change.Paired f i j)
  {G : (↑({i,j} : Finset I) : Type) → Type} [∀ x,Fintype (G x)] [∀ x,AddCommGroup (G x)]
  {T : ∀ x, Projective (D x.val) (G x)} {F : ∀ x : (↑({i,j} : Finset I) : Type), Rot (D x.val)}
  {a : ∀ x, G x → ℂ} {M : Menu} {d : ℕ}

include hr in
theorem registered_pair_form
    (hLoc : ∀ x, (T x).Located M (F x) (a x))
    (hd : ∀ x : (↑({i,j} : Finset I) : Type), Fintype.card (D x.val) ≤ d)
    (hTest : (Projective.batch (D := fun x : (↑({i,j} : Finset I) : Type) => D x.val) T).DensityTest
      (reduced f (Bundle.view D {i,j}))) :
    ∃ z : ℂ,z ≠ 0 ∧ ∀ u v,z * ((F (pairFirst i j)).val * Q.W * (F (pairSecond i j)).valᵀ) u v ∈
      (FiniteForm.registered M d 2).values := by
  let g (x : Slice D ({i,j} : Finset I)) := Q.W (x (pairFirst i j)) (x (pairSecond i j))
  have hρ : reduced f (Bundle.view D {i,j}) = Q.weight • vecMulVec g (star g) :=
    separated (fun x => Q.value x)
  have hnorm : (Q.weight • star g) ⬝ᵥ g = 1 := by
    have tr := reduced_trace f (Bundle.view D ({i,j} : Finset I)) hr.normalized
    rw [hρ,Matrix.trace_smul,Matrix.trace_vecMulVec,dotProduct_comm] at tr
    rwa [smul_dotProduct]
  have hg : g ≠ 0 := fun e => (by rw [e,dotProduct_zero] at hnorm; exact zero_ne_one hnorm)
  have hg' : Q.weight • star g ≠ 0 := fun e => (by rw [e,zero_dotProduct] at hnorm; exact zero_ne_one hnorm)
  have hb : Fintype.card (↑({i,j} : Finset I) : Type) ≤ 2 := by
    rw [Fintype.card_coe,Finset.card_pair Q.distinct]
  have hTest' : (Projective.batch (D := fun x : (↑({i,j} : Finset I) : Type) => D x.val) T).DensityTest
      (Q.weight • vecMulVec g (star g)) := hρ ▸ hTest
  obtain ⟨z,Y,hz,eq,hY⟩ := registered_form hLoc hd hb hg hg' (Projective.local_lines T hnorm hTest')
  refine ⟨z⁻¹,inv_ne_zero hz,?_⟩
  intro u v
  let x := (pairCoords (D := D) Q.distinct).symm (u,v)
  have ex : (x (pairFirst i j),x (pairSecond i j)) = (u,v) := by
    rw [← pairCoords_apply Q.distinct x]
    exact Equiv.apply_symm_apply _ _
  have eu : x (pairFirst i j) = u := congrArg Prod.fst ex
  have ev : x (pairSecond i j) = v := congrArg Prod.snd ex
  have ef := pairedFrame_entry Q.distinct F Q.W x
  rw [eu,ev] at ef
  have e := congrFun eq x
  change (frame F *ᵥ g) x = z * Y x at e
  rw [ef] at e
  rw [e,← mul_assoc,inv_mul_cancel₀ hz,one_mul]
  exact hY x

end Holant.Pauli.FiniteForm
