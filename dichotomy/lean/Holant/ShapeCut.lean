import Holant.ShapeField
import Holant.AdjointCone
import Holant.CookTerminal

/-!
# Realizing a cut sheet

Two equality vertices expose the two sides of the marked sheet. This
also works when a permutation fixes the mark or there are no other
sheets. In particular, the conjugate label becomes an adjoint return
on the original pair of wire types.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Holant.Interpolation Invariant Gauge Matrix
variable {D : Type} {n : ℕ}

def line : State base D ≃ (Bool → D) where
  toFun x c := x c ()
  invFun x c _ := x c
  left_inv _ := rfl
  right_inv _ := rfl

theorem physical_line (T : Four D) (x y : State base D) :
    physical T x y = T (merge (line x) (line y)) := by
  apply congrArg T
  funext p
  rcases p with ⟨_|_,_|_⟩ <;> rfl

namespace Cut

def pins (n : ℕ) : Bundle Bool where
  port _ := Option (Fin n)

abbrev Sites (n : ℕ) := Option (Option (Fin n))

def incoming : Sites n × Unit ≃ Option (Fin n) ⊕ Unit where
  toFun
    | (none,_) => .inr ()
    | (some i,_) => .inl i
  invFun
    | .inr _ => (none,())
    | .inl i => (some i,())
  left_inv := by rintro ⟨_|_,_⟩ <;> rfl
  right_inv := by rintro (_|_) <;> rfl

def outgoing (p : Equiv.Perm (Option (Fin n))) :
    Sites n × Unit ≃ Option (Fin n) ⊕ Unit :=
  (Equiv.prodCongr (Equiv.swap (none : Sites n) (some none)) (Equiv.refl Unit)).trans
    (incoming.trans (Equiv.sumCongr p (Equiv.refl Unit)))

def shape (s : CutIndex) : Block base base (pins s.1) (Sites s.1) Bool where
  label
    | some (some _) => true
    | _ => false
  entry _ := incoming
  exit c := outgoing (s.2 c)

def words (n : ℕ) : State (pins n) D ≃ Words (Option (Fin n)) D where
  toFun x i c := x c i
  invFun x c i := x i c
  left_inv _ := rfl
  right_inv _ := rfl

variable (s : CutIndex) (x y : State base D) (z : State (pins s.1) D)

theorem in_fresh : Block.coordinates (shape s).entry z x none = x := rfl

theorem in_old (i : Option (Fin s.1)) :
    Block.coordinates (shape s).entry z x (some i) = line.symm (words _ z i) := rfl

theorem out_fresh :
    Block.coordinates (shape s).exit z y none = line.symm (shuffle s.2 (words _ z) none) := rfl

theorem out_old :
    Block.coordinates (shape s).exit z y (some none) = y := rfl

theorem out_sheet (i : Fin s.1) :
    Block.coordinates (shape s).exit z y (some (some i)) =
      line.symm (shuffle s.2 (words _ z) (some i)) := rfl

end Cut
end Holant.Cook.Directed
