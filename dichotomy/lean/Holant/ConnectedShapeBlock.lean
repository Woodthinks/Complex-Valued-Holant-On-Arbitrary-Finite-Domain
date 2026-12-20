import Holant.ConnectedTensor
import Holant.ManyStar

/-! A directed block admits a restriction to any subfamily of colours.
For a product gate the two restrictions are evaluated independently,
including the identity vertices used to pad the block. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Many.CutShape
open Cook.Directed Matrix

variable {C A B D W : Type} {H E : Bundle C}

def left (e : C ≃ A ⊕ B) (a : A) : C := e.symm (.inl a)
def right (e : C ≃ A ⊕ B) (b : B) : C := e.symm (.inr b)

def part (f : A → C) (H : Bundle C) : Bundle A where
  port a := H.port (f a)

def split (e : C ≃ A ⊕ B) (H : Bundle C) (D : Type) :
    State H D ≃ State (part (left e) H) D × State (part (right e) H) D :=
  (Equiv.piCongrLeft (fun c => H.port c → D) e.symm).symm.trans
    (Equiv.sumPiEquivProdPi (fun i => H.port (e.symm i) → D))

def restrict (f : A → C) (J : Block (root C) H E W Bool) :
    Block (root A) (part f H) (part f E) W Bool where
  label := J.label
  entry a := J.entry (f a)
  exit a := J.exit (f a)

theorem sum_split {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (s : I ≃ J × K) (f : I → ℂ) (g : J → ℂ) (h : K → ℂ)
    (eq : ∀ i,f i = g (s i).1 * h (s i).2) :
    (∑ i,f i) = (∑ j,g j) * ∑ k,h k := by
  calc
    _ = ∑ p : J × K,g p.1 * h p.2 := Fintype.sum_equiv s _ _ eq
    _ = _ := by
      rw [Fintype.sum_prod_type,Finset.sum_mul]
      simp only [Finset.mul_sum]

variable [Fintype C] [Fintype A] [Fintype B] [DecidableEq D]

theorem padded_cut (e : C ≃ A ⊕ B) (U : Op A D) (V : Op B D)
    (b : Bool) (x y : State (root C) D) :
    padded (cutTensor e U V) b x y =
      padded U b (fun a => x (left e a)) (fun a => y (left e a)) *
      padded V b (fun a => x (right e a)) (fun a => y (right e a)) := by
  cases b
  · simp only [padded,Bool.false_eq_true,ite_false,Matrix.one_apply]
    by_cases eq : x = y
    · subst y
      simp
    rw [ite_eq_right eq]
    by_cases l : (fun a => x (left e a)) = (fun a => y (left e a))
    · have r : (fun a => x (right e a)) ≠ (fun a => y (right e a)) :=
        fun hr => eq ((split e (root C) D).injective (Prod.ext l hr))
      rw [ite_eq_right r,mul_zero]
    · rw [ite_eq_right l,zero_mul]
  · rfl

variable [DecidableEq C] [DecidableEq A] [DecidableEq B] [Fintype D] [Fintype W]

theorem value_cut (e : C ≃ A ⊕ B) (U : Op A D) (V : Op B D)
    (J : Block (root C) H E W Bool) (x y : State H D) :
    J.value (padded (cutTensor e U V)) x y =
      (restrict (left e) J).value (padded U) (split e H D x).1 (split e H D y).1 *
      (restrict (right e) J).value (padded V) (split e H D x).2 (split e H D y).2 := by
  simp only [Block.value,Matrix.of_apply]
  apply sum_split (split e E D)
  intro z
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  exact padded_cut e U V (J.label w) (Block.coordinates J.entry z x w)
    (Block.coordinates J.exit z y w)

theorem shape_of_block (U : Op C D) (J : Block (root C) H E W Bool) :
    Shape (start U) H (J.value (padded U)) := by
  let K : Block (root C) H E W (Gate (root C) D) :=
    ⟨fun w => padded U (J.label w),J.entry,J.exit⟩
  exact ⟨W,inferInstance,E,K,fun w => ⟨J.label w,rfl⟩,rfl⟩

theorem block_of_shape (T : Op C D) {M : Gate H D} (h : Shape (start T) H M) :
    ∃ (W : Type) (_ : Fintype W) (E : Bundle C) (J : Block (root C) H E W Bool),
      J.value (padded T) = M := by
  obtain ⟨W,hW,E,J,labels,hJ⟩ := h
  change ∀ w,∃ b,padded T b = J.label w at labels
  choose t ht using labels
  let K : Block (root C) H E W Bool := ⟨t,J.entry,J.exit⟩
  refine ⟨W,hW,E,K,Eq.trans ?_ hJ⟩
  ext x y
  simp only [K,Block.value,Matrix.of_apply,ht,id_eq]

end Holant.Many.CutShape
