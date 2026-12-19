import Holant.ChannelFlagApartment

/-!
# Semilinear transport of frames and flags

Extending the matrix of a frame and its inverse gives a frame over
the target field. Restricting a flag along an automorphism is an
isometry for the common-apartment metric.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Packed

open Module Finset
open scoped Classical

variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

open Physical (Group)

namespace Powers

variable {L : Type} [Field L]


variable (φ : K →+* L)

def coords (v : D → K) : D → L := fun j => φ (v j)

def matrix (b : Axis K D) := Fiber.transition (Pi.basisFun K D) b

def pushed (b : Axis K D) : Axis L D :=
  (Fiber.transition_surj (Pi.basisFun L D) (Units.map φ.mapMatrix.toMonoidHom (matrix b))).choose

theorem matrix_pushed (b : Axis K D) :
    matrix (pushed φ b) = Units.map φ.mapMatrix.toMonoidHom (matrix b) :=
  (Fiber.transition_surj (Pi.basisFun L D) _).choose_spec

theorem column (b : Axis K D) (i j : D) :
    (matrix b).inv j i = b i j :=
  Pi.basisFun_repr K D (b i) j

theorem row (b : Axis K D) (v : D → K) (i : D) :
    (∑ j, (matrix b).val i j * v j) = b.repr v i := by
  simpa only [Pi.basisFun_repr,matrix,Fiber.transition,Basis.toMatrix_apply] using b.sum_repr_mul_repr (Pi.basisFun K D) v i

theorem pushed_apply (b : Axis K D) (i : D) : pushed φ b i = coords φ (b i) := by
  funext j
  rw [← column,matrix_pushed]
  exact congrArg φ (column b i j)

theorem pushed_repr (b : Axis K D) (v : D → K) (i : D) :
    (pushed φ b).repr (coords φ v) i = φ (b.repr v i) := by
  rw [← row,matrix_pushed,← row,map_sum]
  exact sum_congr rfl fun _ _ => (map_mul φ _ _).symm

def restrictFlag (x : Flag L (D → L)) : Flag K (D → K) where
  ht v := x.ht (coords φ v)
  zero := by simp [show coords φ (0 : D → K) = 0 by ext; simp [coords],x.zero]
  lower v hv := x.lower _ fun e => hv (funext fun j =>
    φ.injective ((congrFun e j).trans (map_zero φ).symm))
  upper _ := x.upper _
  add v w := by rw [show coords φ (v+w) = coords φ v + coords φ w by ext; simp [coords]]; exact x.add _ _
  smul a v := by
    rw [show coords φ (a • v) = φ a • coords φ v by ext; simp [coords]]
    exact x.smul _ _

variable (σ : L ≃+* L)

def twist (x : Flag L (D → L)) := restrictFlag σ.symm.toRingHom x

omit [Fintype D] [DecidableEq D] in
theorem twist_coord (x : Flag L (D → L)) (v : D → L) :
    (twist σ x).ht (coords σ.toRingHom v) = x.ht v := by
  change x.ht _ = x.ht _
  exact congrArg x.ht (by ext; simp [coords])

theorem twist_reading (x : Flag L (D → L)) (b : Axis L D) (i : D) :
    (twist σ x).ht (pushed σ.toRingHom b i) = x.ht (b i) := by
  rw [pushed_apply,twist_coord]

theorem twist_adapted {x : Flag L (D → L)} {b : Axis L D} (h : Adapted x b) :
    Adapted (twist σ x) (pushed σ.toRingHom b) := by
  intro v i hv
  obtain ⟨w,rfl⟩ : ∃ w, coords σ.toRingHom w = v :=
    ⟨coords σ.symm.toRingHom v,by ext; simp [coords]⟩
  rw [twist_reading,twist_coord]
  rw [pushed_repr] at hv
  exact h w i (fun e => hv (by rw [e,map_zero]))

variable [Finite L]

omit [DecidableEq D] in
theorem twist_isometry (x y : Flag L (D → L)) :
    squared (twist σ x) (twist σ y) = squared x y := by
  classical
  obtain ⟨b,hx,hy⟩ := adapted_pair x y
  rw [squared_eq hx hy,squared_eq (twist_adapted σ hx) (twist_adapted σ hy)]
  simp only [twist_reading]

omit [DecidableEq C] [DecidableEq D] in
theorem twist_dist (x y : Point L C D) :
    distSq (fun c => twist σ (x c)) (fun c => twist σ (y c)) = distSq x y :=
  sum_congr rfl fun _ _ => twist_isometry σ _ _


end Powers

end Packed

end Holant.Channel.Filtration