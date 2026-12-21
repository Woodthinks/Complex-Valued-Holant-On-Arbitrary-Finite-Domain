import Holant.Network
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A self-dual binary code for a Holant wiring. Internal equalities
are imposed simultaneously. A functional on the cut that annihilates
the surviving words factors through the internal mismatch map. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Holant.Framework.BinaryCode
open Matrix Submodule
abbrev K := ZMod 2
abbrev Code (D : Type) := Submodule K (D → K)
variable {D E B : Type}

def Dual [Fintype D] (C : Code D) : Prop :=
  ∀ y, y ∈ C ↔ ∀ x ∈ C, x ⬝ᵥ y=0

theorem bit (a : K) : a=0 ∨ a=1 := by
  revert a
  decide

theorem plus_zero {a b : K} : a+b=0 ↔ a=b := by
  revert a b
  decide

theorem selfsq (a : K) : a*a=a := by
  rcases bit a with rfl|rfl <;> simp

theorem Dual.ones [Fintype D] {C : Code D} (h : Dual C) : 1 ∈ C := by
  rw [h]
  intro x m
  have z := (h x).mp m x m
  simpa [dotProduct,selfsq] using z

abbrev Site (E B : Type) := E × Bool ⊕ B

def join (u : E → K) (x : B → K) : Site E B → K :=
  Sum.elim (fun p => u p.1) x

def diff : (Site E B → K) →ₗ[K] (E → K) where
  toFun w i := w (.inl (i,true)) + w (.inl (i,false))
  map_add' _ _ := funext fun _ => add_add_add_comm _ _ _ _
  map_smul' _ _ := funext fun _ => (mul_add _ _ _).symm

def out : (Site E B → K) →ₗ[K] (B → K) where
  toFun w i := w (.inr i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def trim (C : Code (Site E B)) : Code B :=
  (C ⊓ diff.ker).map out

variable {C : Code (Site E B)}

theorem trimmed {x : B → K} : x ∈ trim C ↔ ∃ u, join u x ∈ C := by
  constructor
  · rintro ⟨w,⟨m,z⟩,rfl⟩
    refine ⟨fun i => w (.inl (i,true)),?_⟩
    suffices join (fun i => w (.inl (i,true))) (out w)=w by rwa [this]
    funext i
    rcases i with ⟨i,_|_⟩|i
    · exact plus_zero.mp (congrFun (LinearMap.mem_ker.mp z) i)
    · rfl
    · rfl
  · rintro ⟨u,m⟩
    exact ⟨_,⟨m,LinearMap.mem_ker.mpr (funext fun i => CharTwo.add_self_eq_zero (u i))⟩,rfl⟩

variable [Fintype E] [Fintype B]

theorem dot_join (w : Site E B → K) (u : E → K) (y : B → K) :
    w ⬝ᵥ join u y = diff w ⬝ᵥ u + out w ⬝ᵥ y := by
  simp only [dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,
    join,Sum.elim_inl,Sum.elim_inr,diff,out,LinearMap.coe_mk,AddHom.coe_mk,add_mul]

theorem balance (L : (E → K) →ₗ[K] K) :
    ∃ u : E → K, ∀ z, z ⬝ᵥ u = L z := by
  refine ⟨fun i => L (Pi.basisFun K E i),fun z => ?_⟩
  have e := congrArg L ((Pi.basisFun K E).sum_repr z)
  simpa only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul,dotProduct] using e

theorem Dual.boundary (h : Dual C) : Dual (trim C) := by
  intro y
  constructor
  · intro m x t
    obtain ⟨u,u1⟩ := trimmed.mp t
    obtain ⟨v,v1⟩ := trimmed.mp m
    have e := (h _).mp v1 _ u1
    rw [dot_join,show diff (join u x)=0 from funext fun i => CharTwo.add_self_eq_zero (u i),
      zero_dotProduct,zero_add] at e
    exact e
  intro ann
  let F := diff.comp C.subtype
  let l : Module.Dual K C :=
    { toFun := fun w => out w.val ⬝ᵥ y
      map_add' := fun a b => add_dotProduct (out a.val) (out b.val) y
      map_smul' := fun a b => smul_dotProduct a (out b.val) y }
  have hl : l ∈ F.dualMap.range := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,mem_dualAnnihilator]
    exact fun w e => ann (out w.val) ⟨w.val,⟨w.property,e⟩,rfl⟩
  obtain ⟨L,e⟩ := hl
  obtain ⟨u,eq⟩ := balance L
  refine trimmed.mpr ⟨u,(h _).mpr ?_⟩
  intro w m
  rw [dot_join,plus_zero,eq]
  exact LinearMap.congr_fun e ⟨w,m⟩

end Holant.Framework.BinaryCode
