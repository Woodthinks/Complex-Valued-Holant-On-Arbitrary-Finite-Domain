import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Abel

/-!
# Averaging on one affine layer

A mean over a number of points coprime to the characteristic can be
formed with ternary affine additions alone. No scalar multiplication
on the underlying space of corrections is needed.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Extension


open Finset
open scoped Classical

variable {X I J K : Type} [Field K] [Fintype J] {p : ℕ} [CharP K p]

theorem affine_sum (S : Set X) (f : X → I → K) {a : X} (ha : a ∈ S)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∃ z ∈ S, f z = f x - f a + f y)
    (b : J → X) (hb : ∀ j, b j ∈ S) (m : ℕ) :
    ∃ z ∈ S, f z - f a = m • ∑ j, (f (b j) - f a) := by
  let T : AddSubmonoid (I → K) :=
    { carrier := {u | ∃ x ∈ S, f x - f a = u}
      zero_mem' := ⟨a,ha,sub_self _⟩
      add_mem' := by
        rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
        obtain ⟨z,hz,e⟩ := h x hx y hy
        exact ⟨z,hz,by rw [e]; abel⟩ }
  exact T.nsmul_mem (T.sum_mem fun j _ => ⟨b j,hb j,rfl⟩) m

theorem affine_mean (S : Set X) (f : X → I → K) {a : X} (ha : a ∈ S)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∃ z ∈ S, f z = f x - f a + f y)
    (b : J → X) (hb : ∀ j, b j ∈ S) (hc : (Fintype.card J).Coprime p) :
    ∃ z ∈ S, ∃ m : K, ∀ i, f z i = m * ∑ j, f (b j) i := by
  let n := Fintype.card J
  let m := ((n : ZMod p)⁻¹).val
  have e : (m : K) * (n : K) = 1 := by
    have hm : (m : ZMod p) * (n : ZMod p) = 1 := ZMod.val_inv_mul hc
    simpa only [map_mul,map_natCast,map_one] using congrArg (ZMod.castHom (dvd_refl p) K) hm
  obtain ⟨z,hz,he⟩ := affine_sum S f ha h b hb m
  refine ⟨z,hz,m,fun i => ?_⟩
  have hi := congrFun he i
  simp only [Pi.sub_apply,Pi.smul_apply,Finset.sum_apply,sum_sub_distrib,sum_const,
    card_univ,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply] at hi
  rw [mul_sub,← mul_assoc,show (m : K) * (Fintype.card J : K) = 1 from e,one_mul] at hi
  exact add_right_cancel (by simpa only [sub_eq_add_neg] using hi : _ + (-f a i) = _ + (-f a i))


end Extension

end Holant.Channel.Filtration