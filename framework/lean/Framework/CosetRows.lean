import Holant.Marginal

/-! A support symmetry preserving every unchanged bundle suffices for the three-bundle marginal identities. The bundles may have unrelated index types. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
noncomputable section
namespace Holant.Framework.Translate
open Marginal

variable {X Y Z : Type} (t : Tensor X Y Z)

def Stable (p : Equiv.Perm X) (q : Equiv.Perm Y) (r : Equiv.Perm Z) :=
  ∀ x y z, t (p x) (q y) (r z)=t x y z

def Homogeneous : Prop :=
  ∀ x y z u v w, t x y z ≠ 0 → t u v w ≠ 0 →
    ∃ p q r, Stable t p q r ∧ p x=u ∧ q y=v ∧ r z=w ∧
      (x=u → p=1) ∧ (y=v → q=1) ∧ (z=w → r=1)

variable [Fintype X] [Fintype Y] [Fintype Z]
variable {t} {p : Equiv.Perm X} {q : Equiv.Perm Y} {r : Equiv.Perm Z}

omit [Fintype Y] [Fintype Z] in
theorem Stable.joint_eq (h : Stable t p q r) (y z v w) :
    joint t (q y) (r z) (q v) (r w)=joint t y z v w := by
  rw [joint,← Equiv.sum_comp p]
  simp only [show ∀ a b c, t (p a) (q b) (r c)=t a b c from h,joint]

omit [Fintype Y] in
theorem Stable.first_eq (h : Stable t p q r) (y v) :
    first t (q y) (q v) = first t y v := by
  rw [first,← Equiv.sum_comp r]
  simp only [h.joint_eq,first]

omit [Fintype Z] in
theorem Stable.second_eq (h : Stable t p q r) (z w) :
    second t (r z) (r w) = second t z w := by
  rw [second,← Equiv.sum_comp q]
  simp only [h.joint_eq,second]

omit [Fintype Y] [Fintype Z] in
theorem shared {y z v w} (n : joint t y z v w ≠ 0) :
    ∃ x, t x y z ≠ 0 ∧ t x v w ≠ 0 := by
  obtain ⟨x,_,a⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
  exact ⟨x,left_ne_zero_of_mul a,star_ne_zero.mp (right_ne_zero_of_mul a)⟩

omit [Fintype Y] in
theorem same_row (h : Homogeneous t) {y v} (s : first t y v ≠ 0) (x z) :
    t x v z = t x y z := by
  obtain ⟨b,_,n⟩ := Finset.exists_ne_zero_of_sum_ne_zero s
  obtain ⟨a,g,k⟩ := shared n
  obtain ⟨p,q,r,e,_,u,_,f,_,j⟩ := h _ _ _ _ _ _ g k
  rw [← u,← e x y z,f rfl,j rfl]
  rfl

omit [Fintype Z] in
theorem same_col (h : Homogeneous t) {z w} (s : second t z w ≠ 0) (x y) :
    t x y w=t x y z := by
  obtain ⟨b,_,n⟩ := Finset.exists_ne_zero_of_sum_ne_zero s
  obtain ⟨a,g,k⟩ := shared n
  obtain ⟨p,q,r,e,_,_,u,f,j,_⟩ := h _ _ _ _ _ _ g k
  rw [← u,← e x y z,f rfl,j rfl]
  rfl

end Holant.Framework.Translate
