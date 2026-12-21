import Framework.Spaces

/-! Tensor products, caps, and contraction of a whole ordered boundary. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Framework.Spaces
variable {D A B C : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}

def prod (f : Table D A) (g : Table D B) : Table D (A ⊕ B) :=
  fun x => f (x ∘ Sum.inl) * g (x ∘ Sum.inr)

theorem product {f : Table D A} {g : Table D B}
    (h : f ∈ on F A) (k : g ∈ on F B) : prod f g ∈ on F _ := by
  let e : A ≃ Empty ⊕ A := (Equiv.emptySum _ _).symm
  let t : B ≃ Empty ⊕ B := (Equiv.emptySum _ _).symm
  have l := paired (change h e) (change k t)
  have p : pair (fun x => f (x ∘ e)) (fun x => g (x ∘ t)) = prod f g := by
    funext x
    rw [pair,Fintype.sum_unique]
    rfl
  rwa [p] at l

variable [Fintype A] [DecidableEq A]

def apply (f : Table D A) (g : Table D (A ⊕ B)) : Table D B :=
  fun x => ∑ z, f z * g (Sum.elim z x)

theorem apply_mem {f : Table D A} {g : Table D (A ⊕ B)}
    (h : f ∈ on F _) (k : g ∈ on F _) : apply f g ∈ on F _ := by
  let e : A ≃ A ⊕ Empty := (Equiv.sumEmpty _ _).symm
  exact change (paired (change h e) k) (Equiv.emptySum Empty B)

theorem erase {f : Table D B} {g h : Table D A} (m : prod g f ∈ on F _) (e : h ∈ on F _)
    (n : ∑ z, h z * g z ≠ 0) : f ∈ on F B := by
  have p := apply_mem e m
  have s : apply h (prod g f) = (∑ z, h z * g z) • f := by
    funext x
    simp only [apply,prod,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]
    rfl
  rw [s] at p
  exact ((on _ _).smul_mem_iff n).mp p

end Holant.Framework.Spaces
