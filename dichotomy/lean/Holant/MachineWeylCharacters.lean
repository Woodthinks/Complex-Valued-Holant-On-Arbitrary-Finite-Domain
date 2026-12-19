import Holant.MachineEigenlines
import Holant.MachineChart

/-!
# Polynomial equations for an unspecified character table

Take the two source groups as fixed finite abelian groups. The
actual bicharacter is an unknown. Fourier cancellation expresses
separation by equations when the character group order is a unit.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Weyl
open Quadratic

variable {G B k : Type} [AddCommGroup G] [AddCommGroup B]
  [Fintype B] [DecidableEq G]

abbrev Identity (G B : Type) := B ⊕ (B × G × G) ⊕ (B × B × G) ⊕ G

def check [CommRing k] (v : B → G → k) : Identity G B → k
  | .inl b => v b 0 - 1
  | .inr (.inl (b,x,y)) => v b (x+y) - v b x * v b y
  | .inr (.inr (.inl (b,c,x))) => v (b+c) x - v b x * v c x
  | .inr (.inr (.inr x)) => if x = 0 then 0 else ∑ b, v b x

theorem check_map {l : Type} [CommRing k] [CommRing l] (u : k →+* l)
    (v : B → G → k) (j : Identity G B) :
    u (check v j) = check (fun b x => u (v b x)) j := by
  rcases j with b|⟨b,x,y⟩|⟨b,c,x⟩|x <;> simp [check,apply_ite u]

variable [Field k]

theorem checked (P : Characters G B k) : ∀ j, check P.val j = 0 := by
  rintro (b|⟨b,x,y⟩|⟨b,c,x⟩|x)
  · rw [check,P.zero,sub_self]
  · rw [check,P.add,sub_self]
  · rw [check,P.left,sub_self]
  · rw [check]
    split
    · rfl
    next ne => exact P.orthogonal ne

def chars (v : B → G → k) (hb : (Fintype.card B : k) ≠ 0) (h : ∀ j, check v j = 0) :
    Characters G B k where
  val := v
  add := fun b x y => sub_eq_zero.mp (h (.inr (.inl (b,x,y))))
  left := fun b c x => sub_eq_zero.mp (h (.inr (.inr (.inl (b,c,x)))))
  nz := by
    intro b x h0
    have a : v b (x + -x) = v b x * v b (-x) :=
      sub_eq_zero.mp (h (.inr (.inl (b,x,-x))))
    have z : v b 0 = 1 := sub_eq_zero.mp (h (.inl b))
    rw [add_neg_cancel,z,h0,zero_mul] at a
    exact one_ne_zero a
  separates := by
    intro x hx
    by_contra! z
    have a := h (.inr (.inr (.inr x)))
    simp [check,hx,z,hb] at a

end Holant.Oracle.Chart.Weyl
