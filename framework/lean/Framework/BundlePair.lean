import Framework.Partition

/-! Splitting each boundary bundle of a directed test into two independent state slots, including empty bundles. -/
set_option autoImplicit false
set_option maxHeartbeats 810000
noncomputable section
namespace Holant.Framework.Bundled
open _root_.Holant.Directed

def Side (X Y : Type) : Bool → Type
  | false => X
  | true => Y

@[instance_reducible] def fin (X Y : Type) [Fintype X] [Fintype Y] : (t : Bool) → Fintype (Side X Y t)
  | false => inferInstanceAs (Fintype X)
  | true => inferInstanceAs (Fintype Y)

variable {D L : Type}

def split (n : ℕ) : (Fin n → D × L) ≃ ((t : Bool) → (Fin n → Side D L t)) where
  toFun x
    | false => Prod.fst ∘ x
    | true => Prod.snd ∘ x
  invFun g i := (g false i,g true i)
  left_inv _ := rfl
  right_inv g := by funext t; cases t <;> rfl

variable {a b c : ℕ} (g : Test a b c) [Fintype D] [Fintype L] [DecidableEq D] [DecidableEq L]
variable (T : Four D) (R : Four L)

def half : (t : Bool) → Marginal.Tensor (Fin a → Side D L t)
    (Fin b → Side D L t) (Fin c → Side D L t)
  | false => output g T (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
  | true => output g R (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)

def join (T : Four D) (R : Four L) : Four (D × L) := fun x => T (Prod.fst ∘ x)*R (Prod.snd ∘ x)

theorem pass (ht : Ordinary T) (hr : Ordinary R)
    {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (u : X ≃ (Fin a → D × L)) (v : Y ≃ (Fin b → D × L)) (w : Z ≃ (Fin c → D × L))
    (e : ∀ x y z, output g (join T R) u v w x y z=
      half g T R false (Prod.fst ∘ u x) (Prod.fst ∘ v y) (Prod.fst ∘ w z) *
      half g T R true (Prod.snd ∘ u x) (Prod.snd ∘ v y) (Prod.snd ∘ w z)) :
    Marginal.Pass (output g (join T R) u v w) := by
  let _ := fin D L
  refine BinaryFactors.pass_product _ (half g T R) (u.trans (split a)) (v.trans (split b))
      (w.trans (split c)) ?_ ?_
  · rintro (_|_)
    · exact ht a b c g _ _ _ (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    exact hr a b c g _ _ _ (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
  intro x y z
  rw [Fintype.prod_bool,mul_comm]
  exact e x y z

end Holant.Framework.Bundled
