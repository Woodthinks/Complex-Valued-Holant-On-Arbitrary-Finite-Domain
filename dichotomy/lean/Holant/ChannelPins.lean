import Holant.ChannelSupport

/-!
# Oriented boundary positions

Each position records one loop type and one variance. A pair of copies of
the same boundary, with the second copy conjugated, is an endomorphism.
This makes vertex products and wire contractions operations on open cones.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Pins

open Matrix Cook.Directed Cook.Directed.Bundle
open scoped Kronecker

variable {D I J F X Y : Type}

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev pins (p : I → Port) : Bundle Bool where
  port c := {i : I // (p i).1 = c}

def read (p : I → Port) : State (pins p) D ≃ (I → D) where
  toFun x i := x (p i).1 ⟨i,rfl⟩
  invFun z _ i := z i.val
  left_inv x := by
    funext c i
    obtain ⟨i,h⟩ := i
    subst c
    rfl
  right_inv _ := rfl

abbrev site (D : Type) (p : I → Port) : Placement Bool D (I → D) :=
  ⟨pins p,fun _ i => (p i.val).2,read p⟩

theorem view (p : I → Port) (x y : State (pins p) D) (i : I) :
    (site D p).view x y i = if (p i).2 then read p y i else read p x i := rfl

def pieces (p : I → Port) (q : J → Port) :
    Match (pins (Sum.elim p q)) ((pins p).join (pins q)) := fun _ =>
  { toFun := fun s => match s with
      | ⟨.inl i,h⟩ => .inl ⟨i,h⟩
      | ⟨.inr j,h⟩ => .inr ⟨j,h⟩
    invFun := fun s => match s with
      | .inl i => ⟨.inl i.val,i.property⟩
      | .inr j => ⟨.inr j.val,j.property⟩
    left_inv := by rintro ⟨_|_,_⟩ <;> rfl
    right_inv := by rintro (_|_) <;> rfl }

theorem sum_order (D : Type) (p : I → Port) (q : J → Port) :
    Placement.Order ((site D p).pair (site D q)) (site D (Sum.elim p q))
      (Equiv.sumArrowEquivProdArrow I J D).symm := by
  refine ⟨pieces p q,fun _ _ => ?_⟩
  funext i
  cases i <;> rfl

theorem dual (D : Type) (p : I → Port) :
    Placement.Order (site D p).dual (site D (Directed.opposite ∘ p)) (Equiv.refl _) :=
  ⟨fun _ => Equiv.refl _,fun _ _ => rfl⟩

def permute (p : I → Port) (q : J → Port) (e : I ≃ J) (h : ∀ i, q (e i) = p i) :
    Match (pins q) (pins p) := fun c =>
  e.symm.subtypeEquiv (by
    intro j
    rw [← h,Equiv.apply_symm_apply])

theorem read_permute (p : I → Port) (q : J → Port) (e : I ≃ J)
    (h : ∀ i, q (e i) = p i) (x : State (pins p) D) (j : J) :
    read q (pull (permute p q e h) x) j = read p x (e.symm j) := by
  have t (c : Bool) (i : I) (h' : (p i).1 = c) : x c ⟨i,h'⟩ = read p x i := by
    subst c
    rfl
  exact t (q j).1 (e.symm j) (by rw [← h,Equiv.apply_symm_apply])

theorem rename_order (D : Type) (p : I → Port) (q : J → Port) (e : I ≃ J)
    (h : ∀ i, q (e i) = p i) :
    Placement.Order (site D p) (site D q) (e.arrowCongr (Equiv.refl D)) := by
  refine ⟨permute p q e h,fun x y => ?_⟩
  funext j
  change _ = (site D p).view x y (e.symm j)
  rw [view,view,read_permute,read_permute,← h,Equiv.apply_symm_apply]

def gram (f : X → ℂ) : Op X := Matrix.of fun x y => f x * star (f y)

variable [Fintype D] [DecidableEq D] {T : Four D}

def Allowed (T : Four D) (p : I → Port) (f : (I → D) → ℂ) :=
  (site D p).Allows (start T) (gram f)

variable {p : I → Port} {q : J → Port} {f : (I → D) → ℂ} {g : (J → D) → ℂ}

theorem Allowed.rename (hf : Allowed T p f) (q : J → Port) (e : I ≃ J)
    (h : ∀ i, q (e i) = p i) : Allowed T q (fun z => f (z ∘ e)) :=
  (rename_order D p q e h).inverse.move (M := gram f) hf

theorem Allowed.join (hf : Allowed T p f) (hg : Allowed T q g) :
    Allowed T (Sum.elim p q) (fun z => f (z ∘ Sum.inl) * g (z ∘ Sum.inr)) := by
  have m := (sum_order D p q).inverse.move (Placement.Allows.pair (P := site D p) (Q := site D q) (M := gram f) (N := gram g) hf hg)
  unfold Allowed
  convert m using 1
  symm
  ext x y
  change f (x ∘ Sum.inl) * star (f (y ∘ Sum.inl)) * (g (x ∘ Sum.inr) * star (g (y ∘ Sum.inr))) =
    f (x ∘ Sum.inl) * g (x ∘ Sum.inr) * star (f (y ∘ Sum.inl) * g (y ∘ Sum.inr))
  rw [star_mul]
  ring

end Holant.Channel.Pins
