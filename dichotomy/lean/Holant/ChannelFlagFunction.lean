import Holant.ChannelFlagExtension

/-!
# Evaluating the universal orbit family

A ring map on the ring of functions of the edge changes yields
actual invertible matrices over its target. The coordinate family
evaluates to the action of these matrices.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Packed

open Module Finset
open scoped Classical

variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]


open Physical (Group)

variable {L : Type} [Field L]

abbrev Values (K C D : Type) [Field K] [Fintype D] [DecidableEq D] := Group K C D → K

def const : K →+* Values K C D := RingHom.pi fun _ => RingHom.id _

def coord (f : Tensor K C D) (x : Word C D) : Values K C D := fun g => act g f x

variable (φ : Values K C D →+* L)

def sectionMatrix (c : C) (a : Bool) : Matrix D D (Values K C D) :=
  Matrix.of fun i j g => if a then (g c).inv i j else (g c).val i j

omit [Fintype C] [DecidableEq C] in
theorem section_inverse (c : C) (a : Bool) :
    sectionMatrix (K := K) c a * sectionMatrix c (!a) = (1 : Matrix D D (Values K C D)) := by
  ext i j g
  have e : (if a then (g c).inv else (g c).val) *
      (if !a then (g c).inv else (g c).val) = (1 : Matrix D D K) := by
    cases a
    · exact (g c).val_inv
    · exact (g c).inv_val
  have h := congrArg (fun M : Matrix D D K => M i j) e
  cases a <;> simpa [Matrix.mul_apply,sectionMatrix,Matrix.one_apply,ite_apply] using h

def sectionUnit (c : C) : (Matrix D D (Values K C D))ˣ :=
  ⟨sectionMatrix c false,sectionMatrix c true,section_inverse _ false,section_inverse _ true⟩

def point : Group L C D := fun c => Units.map φ.mapMatrix.toMonoidHom (sectionUnit c)

omit [Fintype C] [DecidableEq C] in
theorem point_entry (c : C) (a : Bool) (i j : D) :
    Fiber.entry (point φ c) a i j = φ (fun g => Fiber.entry (g c) a i j) := by
  cases a <;> rfl

theorem coord_sum (f : Tensor K C D) (x : Word C D) :
    coord f x = ∑ y : Word C D, (∏ i : C × Bool,
      (fun g : Group K C D => Fiber.entry (g i.1) i.2 (x i) (y i))) * const (f y) := by
  funext g
  simp only [Finset.sum_apply,Pi.mul_apply,Finset.prod_apply]
  rfl

theorem point_coord (f : Tensor K C D) (x : Word C D) :
    φ (coord f x) = act (point φ) (lift (φ.comp const) f) x := by
  simp only [coord_sum,map_sum,map_mul,map_prod,act,kernel,point_entry,lift,RingHom.comp_apply]


end Packed

end Holant.Channel.Filtration