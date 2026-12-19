import Holant.MachineRingFold
import Mathlib.Data.ZMod.Basic

/-! Polynomial-time arithmetic modulo a variable unary modulus. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Index
variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word}
variable (p : X → ℕ) [∀ x, NeZero (p x)]

def modulo : Index (fun x => ZMod (p x)) :=
  ⟨p, fun x => ⟨fun z => ⟨z.val,z.val_lt⟩,fun i => (i.val : ZMod (p x)),
    ZMod.natCast_zmod_val,fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)⟩⟩

variable {p}

theorem modulo_ops (h : Unary ε ok enc p) :
    (modulo p).RingOps ε ok enc where
  clock := h
  zero := (Unary.const enc 0).cong (fun x => (ZMod.val_zero (n := p x)).symm)
  one := ((Unary.const enc 1).mod h).cong (fun x => by
    change 1 % p x = (1 : ZMod (p x)).val
    simpa only [Nat.cast_one] using (ZMod.val_natCast (p x) 1).symm)
  plus := by
    intro Y code a v w ha hv hw
    exact ((hv.ordinal.add hw.ordinal).mod (h.read a ha)).cong
      (fun y => (ZMod.val_add (v y) (w y)).symm)
  times := by
    intro Y code a v w ha hv hw
    exact ((hv.ordinal.mul hw.ordinal).mod (h.read a ha)).cong
      (fun y => (ZMod.val_mul (v y) (w y)).symm)

theorem RingOps.integer {A : X → Type} [∀ x, CommRing (A x)] {e : Index A}
    (r : e.RingOps ε ok enc) (z : ℤ) : e.Item ε ok enc (fun x => (z : A x)) := by
  apply (r.sub (r.nat (.const _ z.toNat)) (r.nat (.const _ (-z).toNat))).cong
  intro x
  have h : ((z.toNat : ℤ) - ((-z).toNat : ℤ)) = z := by omega
  simpa only [Int.cast_sub,Int.cast_natCast] using congrArg (fun a : ℤ => (a : A x)) h

end Holant.Oracle.Index
