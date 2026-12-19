import Holant.MachineRational
import Holant.ListedSolution

/-! Exact calculations with the rational coordinates of a support point. -/
set_option autoImplicit false
namespace Holant.Oracle
open Encoding

def RatBits {X : Type} (enc : X → Word) (q : X → ℚ) := Computes enc (fun x => rational (q x))

namespace RatBits
variable {X Y : Type} {enc : X → Word} {code : Y → Word} {p q : X → ℚ}

theorem const (enc : X → Word) (q : ℚ) : RatBits enc (fun _ => q) :=
  Builds.const _ _

theorem read (h : RatBits enc q) (r : Y → X) (hr : Computes code (fun y => enc (r y))) :
    RatBits code (fun y => q (r y)) := Builds.read h r hr

theorem cong (h : RatBits enc q) (f : ∀ x, q x = p x) : RatBits enc p := funext f ▸ h

theorem num (h : RatBits enc q) : Signed false (fun _ => True) enc (fun x => (q x).num) :=
  Signed.integer_read (Builds.fst h)

theorem den (h : RatBits enc q) : Binary false (fun _ => True) enc (fun x => (q x).den) :=
  Builds.snd h

theorem parts (n : Signed false (fun _ => True) enc (fun x => (q x).num))
    (d : Binary false (fun _ => True) enc (fun x => (q x).den)) : RatBits enc q :=
  n.integer_write.field d

theorem fraction {a b : X → ℤ} (ha : Signed false (fun _ => True) enc a)
    (hb : Signed false (fun _ => True) enc b)
    (he : ∀ x, (a x : ℚ) / b x = q x) : RatBits enc q :=
  (ha.rational_write hb).congr fun x => congrArg rational (he x)

theorem add (h : RatBits enc p) (g : RatBits enc q) :
    RatBits enc (fun x => p x + q x) := by
  apply fraction ((h.num.mul g.den.signed).add (h.den.signed.mul g.num))
    (h.den.signed.mul g.den.signed)
  intro x
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast]
  rw [← div_add_div _ _ (Nat.cast_ne_zero.mpr (p x).den_ne_zero)
    (Nat.cast_ne_zero.mpr (q x).den_ne_zero),Rat.num_div_den,Rat.num_div_den]

theorem sub (h : RatBits enc p) (g : RatBits enc q) :
    RatBits enc (fun x => p x - q x) := by
  apply fraction ((h.num.mul g.den.signed).sub (h.den.signed.mul g.num))
    (h.den.signed.mul g.den.signed)
  intro x
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  rw [← div_sub_div _ _ (Nat.cast_ne_zero.mpr (p x).den_ne_zero)
    (Nat.cast_ne_zero.mpr (q x).den_ne_zero),Rat.num_div_den,Rat.num_div_den]

theorem mul (h : RatBits enc p) (g : RatBits enc q) :
    RatBits enc (fun x => p x * q x) := by
  apply fraction (h.num.mul g.num) (h.den.signed.mul g.den.signed)
  intro x
  simp only [Int.cast_mul,Int.cast_natCast]
  rw [← div_mul_div_comm,Rat.num_div_den,Rat.num_div_den]

theorem div (h : RatBits enc p) (g : RatBits enc q) :
    RatBits enc (fun x => p x / q x) := by
  apply fraction (h.num.mul g.den.signed) (h.den.signed.mul g.num)
  intro x
  simp only [Int.cast_mul,Int.cast_natCast]
  rw [← div_mul_div_comm,Rat.num_div_den,← inv_div,Rat.num_div_den,div_eq_mul_inv]

theorem le (h : RatBits enc p) (g : RatBits enc q) : Tests enc (fun x => p x ≤ q x) :=
  (((Signed.const _ 0).lt (h.sub g).num).not).iff fun _ => by
    simp only [Rat.num_pos,sub_pos,not_lt]

theorem lt (h : RatBits enc p) (g : RatBits enc q) : Tests enc (fun x => p x < q x) :=
  (g.le h).not.iff fun _ => not_le

theorem eq (h : RatBits enc p) (g : RatBits enc q) : Tests enc (fun x => p x = q x) :=
  (Builds.same h g).iff fun _ => rational_injective.eq_iff

theorem choose {f : X → Prop} [∀ x, Decidable (f x)] (hf : Tests enc f)
    (h : RatBits enc p) (g : RatBits enc q) : RatBits enc (fun x => if f x then p x else q x) := by
  apply (hf.select h g).congr
  intro x
  dsimp only
  split <;> rfl

end RatBits
end Holant.Oracle
