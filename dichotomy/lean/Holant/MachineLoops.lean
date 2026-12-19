import Holant.MachineIndex

/-! Nested bounded quantifiers, sums and products over variable finite sets. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Index

variable {X : Type} {A : X → Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word}
variable (e : Index A)

theorem all {p : ∀ x, A x → Prop} (h : e.Clock ε ok enc)
    (hp : Known ε ok (e.inspect enc) (fun y => p y.1 y.2)) :
    Known ε ok enc (fun x => ∀ a, p x a) := by
  apply (Known.allFin (fun x i => p x ((e.slot x).symm i)) h
    (hp.read (fun y : Range e.length => ⟨y.1,(e.slot y.1).symm y.2⟩) e.input)).iff
  intro x
  exact (e.slot x).symm.surjective.forall.symm

theorem any {p : ∀ x, A x → Prop} (h : e.Clock ε ok enc)
    (hp : Known ε ok (e.inspect enc) (fun y => p y.1 y.2)) :
    Known ε ok enc (fun x => ∃ a, p x a) := by
  apply (e.all (p := fun x a => ¬p x a) h hp.not).not.iff
  intro x
  simp

theorem determine {v : ∀ x, A x} (h : e.Clock ε ok enc)
    (hp : Known ε ok (e.inspect enc) (fun y => y.2 = v y.1)) :
    e.Item ε ok enc v := by
  have r : Known ε ok (atIndex enc e.length) (fun y => y.2 = e.slot y.1 (v y.1)) :=
    (hp.read (fun y : Range e.length => ⟨y.1,(e.slot y.1).symm y.2⟩) e.input).iff
      (fun y => Equiv.symm_apply_eq (e.slot y.1))
  apply (Unary.sum (fun x i => if i = e.slot x (v x) then i.val else 0) h
    (r.choose (Unary.index _ _) (.const _ 0))).cong
  intro x
  simp

variable [∀ x, Fintype (A x)]

theorem sum {f : ∀ x, A x → ℕ} (h : e.Clock ε ok enc)
    (hf : Unary ε ok (e.inspect enc) (fun y => f y.1 y.2)) :
    Unary ε ok enc (fun x => ∑ i, f x i) := by
  apply (Unary.sum (fun x i => f x ((e.slot x).symm i)) h
    (hf.read (fun y : Range e.length => ⟨y.1,(e.slot y.1).symm y.2⟩) e.input)).cong
  exact fun x => (e.slot x).symm.sum_comp (f x)

theorem binarySum {f : ∀ x, A x → ℕ} (h : e.Clock ε ok enc)
    (hf : Binary ε ok (e.inspect enc) (fun y => f y.1 y.2)) :
    Binary ε ok enc (fun x => ∑ i, f x i) := by
  apply (Binary.sum (fun x i => f x ((e.slot x).symm i)) h
    (hf.read (fun y : Range e.length => ⟨y.1,(e.slot y.1).symm y.2⟩) e.input)).cong
  exact fun x => (e.slot x).symm.sum_comp (f x)

theorem intSum {f : ∀ x, A x → ℤ} (h : e.Clock ε ok enc)
    (hf : Signed ε ok (e.inspect enc) (fun y => f y.1 y.2)) :
    Signed ε ok enc (fun x => ∑ i, f x i) := by
  apply (Signed.sum (fun x i => f x ((e.slot x).symm i)) h
    (hf.read (fun y : Range e.length => ⟨y.1,(e.slot y.1).symm y.2⟩) e.input)).cong
  exact fun x => (e.slot x).symm.sum_comp (f x)

theorem product {f : ∀ x, A x → ℕ} (h : e.Clock ε ok enc)
    (hf : Binary ε ok (e.inspect enc) (fun y => f y.1 y.2)) :
    Binary ε ok enc (fun x => ∏ i, f x i) := by
  apply (Binary.product (fun x i => f x ((e.slot x).symm i)) h
    (hf.read (fun y : Range e.length => ⟨y.1,(e.slot y.1).symm y.2⟩) e.input)).cong
  exact fun x => (e.slot x).symm.prod_comp (f x)

end Holant.Oracle.Index
