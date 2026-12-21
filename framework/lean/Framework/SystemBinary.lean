import Framework.Systems

/-! The binary projection of a projective system is a transpose-stable monoid. Its scalar saturation accounts for both the zero class and changes of representative. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Systems
open Matrix Paths

variable {D : Type} [Fintype D] [DecidableEq D] (C : System D)

def serial : Bool ⊕ Bool ≃ Bool ⊕ Bool where
  toFun
    | .inl false => .inr false
    | .inl true => .inl false
    | .inr false => .inl true
    | .inr true => .inr true
  invFun
    | .inl false => .inl true
    | .inl true => .inr false
    | .inr false => .inl false
    | .inr true => .inr true
  left_inv := by decide
  right_inv := by decide

theorem multiplication {M N : Matrix D D ℂ} (u : toTable M ∈ C.val Bool)
    (v : toTable N ∈ C.val Bool) : toTable (M*N) ∈ C.val Bool := by
  exact C.property.close (C.property.rename serial (C.property.times u v))

def binaries : Family D where
  carrier := {M | toTable M ∈ C.val Bool}
  one_mem' := C.property.wire
  mul_mem' := multiplication C

theorem reversible : Reversible (binaries C) := by
  intro M m
  let e : Bool ≃ Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
  exact C.property.rename e (show toTable M ∈ C.val Bool from m)

theorem saturated : directions (binaries C)=binaries C := by
  ext M
  constructor
  · rintro ⟨A,a,c,rfl⟩
    exact C.property.scale c (show toTable A ∈ C.val Bool from a)
  exact fun t => ⟨_,t,1,(one_smul ℂ M).symm⟩

abbrev Projective (D : Type) [Fintype D] [DecidableEq D] :=
  {S : Family D // Reversible S ∧ directions S=S}

def project : Projective D := ⟨binaries C,reversible C,saturated C⟩

theorem level_zero (A : Type) [Fintype A] [IsEmpty A] (f : Table D A) :
    f ∈ C.val A := by
  let x : A → D := isEmptyElim
  let e := Equiv.equivOfIsEmpty Empty A
  have t := C.property.scale (f x) (C.property.rename e C.property.one)
  convert t using 1
  funext y
  simp [Subsingleton.elim y x]

omit [Fintype D] [DecidableEq D] in
theorem table_eq (f : Table D Bool) : toTable (Matrix.of fun i j => f (fun b => if b then j else i))=f :=
  funext fun x => congrArg f ((Equiv.boolArrowEquivProd D).symm_apply_apply x)

def EvenOnly (C : System D) := ∀ (A : Type) [Fintype A], Odd (Fintype.card A) →
  ∀ f ∈ C.val A, f=0

end Holant.Framework.Systems
