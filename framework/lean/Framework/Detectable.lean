import Framework.ClosedSystems

/-! A nonzero polynomial certificate transfers a witness from a hull to an ordinary point. Conjunction and finite universal quantification use products, with no genericity assumption. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Tests
open Interpolation

variable {I J : Type} {P Q : (I → ℂ) → Prop}

def Detectable (P : (I → ℂ) → Prop) :=
  ∀ x, P x → ∃ q : (I → ℂ) → ℂ, Regular q ∧ q x≠0 ∧ ∀ y, q y≠0 → P y

namespace Detectable

theorem of_regular {f : (I → ℂ) → ℂ} (h : Regular f) : Detectable (fun x => f x≠0) :=
  fun _ k => ⟨f,h,k,fun _ e => e⟩

theorem of_difference {f g : (I → ℂ) → ℂ} (h : Regular f) (k : Regular g) :
    Detectable (fun x => f x≠g x) := by
  simpa only [sub_ne_zero] using of_regular (h.sub k)

theorem nonzero : Detectable (fun x : I → ℂ => x≠0) := by
  intro x h
  obtain ⟨i,k⟩ := Function.ne_iff.mp h
  exact ⟨_,Regular.var i,k,fun y t => Function.ne_iff.mpr ⟨i,t⟩⟩

theorem both (h : Detectable P) (k : Detectable Q) : Detectable fun x => P x ∧ Q x := by
  intro x u
  obtain ⟨p,a,b,c⟩ := h x u.1
  obtain ⟨q,f,g,r⟩ := k x u.2
  exact ⟨_,a.mul f,mul_ne_zero b g,fun y t =>
    ⟨c y (left_ne_zero_of_mul t),r y (right_ne_zero_of_mul t)⟩⟩

theorem imply {a : Prop} (h : a → Detectable P) : Detectable fun x => a → P x := by
  intro x u
  by_cases b : a
  · obtain ⟨p,t,k,g⟩ := h b x (u b)
    exact ⟨p,t,k,fun y e _ => g y e⟩
  exact ⟨_,Regular.const 1,one_ne_zero,fun _ _ t => (b t).elim⟩

theorem some {R : J → (I → ℂ) → Prop} (h : ∀ j, Detectable (R j)) :
    Detectable (fun x => ∃ j, R j x) := by
  rintro x ⟨j,k⟩
  obtain ⟨p,a,b,c⟩ := h j x k
  exact ⟨p,a,b,fun y t => ⟨j,c y t⟩⟩

theorem all [Fintype J] {R : J → (I → ℂ) → Prop} (h : ∀ j, Detectable (R j)) :
    Detectable (fun x => ∀ j, R j x) := by
  intro x u
  choose q a b c using fun j => h j x (u j)
  refine ⟨_,Regular.prod a,Finset.prod_ne_zero_iff.mpr (fun j _ => b j),?_⟩
  intro y t j
  exact c j y ((Finset.prod_ne_zero_iff.mp t) j (Finset.mem_univ j))

theorem witness (h : Detectable P) {S : Set (I → ℂ)} {x : I → ℂ} (hx : x ∈ hull S) (k : P x) :
    ∃ y ∈ S, P y := by
  obtain ⟨_,a,b,c⟩ := h x k
  obtain ⟨y,t,w⟩ := hull_witness a hx b
  exact ⟨y,t,c _ w⟩

end Detectable

end Holant.Framework.Tests
