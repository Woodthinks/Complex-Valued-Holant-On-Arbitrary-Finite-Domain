import Holant.ClassicalMarginal

/-! Actions on a bundle of positions and their matrix unfoldings. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Matrix Finset Bundle
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I X Y Z : Type} [Fintype I] [DecidableEq I]
    {B : I → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
    {s t u : Finset I} [Fintype X] [Fintype Y] [Fintype Z]

def kernel (A : Bundle B s X) (M : Op X) (a b : Config B) :=
  if ∀ i ∈ sᶜ, a i = b i then M (A.read a) (A.read b) else 0

def slot (A : Bundle B s X) (M : Op X) (f : Config B → ℂ) : Config B → ℂ :=
  fun a => ∑ b, kernel A M a b * f b

variable (A : Bundle B s X) (J : Bundle B t Y) (f : Config B → ℂ)

omit [Fintype X] [∀ i, Nonempty (B i)] in
theorem slot_add (M N : Op X) :
    slot A (M + N) f = slot A M f + slot A N f := by
  funext a
  simp only [slot,kernel,Matrix.add_apply,Pi.add_apply,← sum_add_distrib]
  exact sum_congr rfl fun b _ => by split <;> simp [add_mul]

omit [Fintype X] [∀ i, Nonempty (B i)] in
theorem slot_sub (M N : Op X) :
    slot A (M - N) f = slot A M f - slot A N f := by
  funext a
  simp only [slot,kernel,Matrix.sub_apply,Pi.sub_apply,← sum_sub_distrib]
  exact sum_congr rfl fun b _ => by split <;> simp [sub_mul]

omit [Fintype X] [∀ i, Nonempty (B i)] in
theorem slot_scale (c : ℂ) (M : Op X) :
    slot A (c • M) f = c • slot A M f := by
  funext a
  simp only [slot,kernel,Matrix.smul_apply,smul_eq_mul,Pi.smul_apply,mul_sum]
  exact sum_congr rfl fun b _ => by split <;> simp [mul_assoc]

omit [∀ i, Nonempty (B i)] in
theorem unfold_slot (h : t = sᶜ) (M : Op X) :
    unfoldAt (slot A M f) A J h = M * unfoldAt f A J h := by
  ext x y
  let a := (A.split J h).symm (x,y)
  change (∑ b, kernel A M a b * f b) = _
  rw [← (A.split J h).symm.sum_comp,Fintype.sum_prod_type,Matrix.mul_apply]
  refine sum_congr rfl fun z _ => ?_
  have e (b : Config B) : (∀ i ∈ sᶜ, a i = b i) ↔ J.read a = J.read b := by
    rw [J.eq,h]
  simp only [kernel,e,a,(A.read_split J h _ _).1,(A.read_split J h _ _).2,
    ite_mul,zero_mul,Finset.sum_ite_eq,mem_univ,ite_true]
  rfl

omit [Fintype X] [Fintype Y] [∀ i, Nonempty (B i)] [∀ i, Fintype (B i)] in
theorem unfold_injective (h : t = sᶜ) :
    Function.Injective (fun f => unfoldAt f A J h) := by
  intro f g e
  funext a
  have eq := congrArg (fun m : Matrix X Y ℂ => m (A.read a) (J.read a)) e
  change f ((A.split J h).symm (A.split J h a)) =
    g ((A.split J h).symm (A.split J h a)) at eq
  simpa using eq

omit [Fintype X] [Fintype Y] [∀ i, Nonempty (B i)] [∀ i, Fintype (B i)] in
theorem unfold_flip (h : t = sᶜ) (g : s = tᶜ) :
    unfoldAt f A J h = (unfoldAt f J A g)ᵀ := by
  ext x y
  apply congrArg f
  apply (A.split J h).injective
  rw [Equiv.apply_symm_apply]
  obtain ⟨hy,hx⟩ := J.read_split A g y x
  exact Prod.ext hx.symm hy.symm

omit [∀ i, Nonempty (B i)] in
theorem opposite_slot (h : t = sᶜ) (M : Op Y) :
    unfoldAt (slot J M f) A J h = unfoldAt f A J h * Mᵀ := by
  have e : s = tᶜ := by simp [h]
  rw [unfold_flip _ _ _ h e,unfold_slot,Matrix.transpose_mul,← unfold_flip A J f h e]

end Holant.Pauli.Change
