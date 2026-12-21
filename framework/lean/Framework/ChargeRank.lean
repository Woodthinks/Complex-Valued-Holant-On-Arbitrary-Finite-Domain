import Framework.Support
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The radical on a boundary is the kernel of restriction to the
coordinates admitting an opposite test. This computes connection rank. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace Holant.Framework.Letters
open Spaces Charge
open scoped Classical
variable {D I B : Type} [Fintype D] [Fintype I] [DecidableEq I] [DecidableEq D]
variable {S : Letters D I} {F : Alphabet D} [Fintype B] [DecidableEq B]

def probe (F : Alphabet D) (B : Type) [Fintype B] [DecidableEq B] :
    on F B →ₗ[ℂ] (on F B → ℂ) where
  toFun f g := ∑ y, f.val y * g.val y
  map_add' _ _ := by ext; simp [add_mul,Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum,mul_assoc]

def Live (S : Letters D I) (F : Alphabet D) (x : B → I) :=
  total S.τ x ∈ S.charges F ∧ -total S.τ x ∈ S.charges F

abbrev Keys (S : Letters D I) (F : Alphabet D) (B : Type) [Fintype B] :=
  {x : B → I // S.Live F x}

def record (S : Letters D I) (F : Alphabet D) (B : Type) [Fintype B] [DecidableEq B] :
    on F B →ₗ[ℂ] (S.Keys F B → ℂ) :=
  LinearMap.pi fun x => (S.read x.val).comp (on F B).subtype

theorem Projectors.onto (p : S.Projectors F) :
    Function.Surjective (S.record F B) := by
  intro c
  let f : Table D B := ∑ x : S.Keys F B, c x • S.word x.val
  have m : f ∈ on F B := Submodule.sum_mem _ fun i _ =>
    (on _ _).smul_mem _ (p.lift i.property.1)
  refine ⟨⟨f,m⟩,?_⟩
  funext j
  change S.read j.val f=c j
  unfold f
  rw [map_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ _) ?_]
  · rw [map_smul,S.delta,ite_eq_left rfl,smul_eq_mul,mul_one]
  intro i _ h
  rw [map_smul,S.delta,ite_eq_right (fun t => h (Subtype.ext t.symm)),smul_zero]

theorem Projectors.radical (p : S.Projectors F) :
    LinearMap.ker (probe F B) = LinearMap.ker (S.record F B) := by
  ext f
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro h
    funext x
    have m : S.Has F (S.τ ∘ x.val) := p.lift (by rw [cancel _ S.inv];exact x.property.2)
    have t := congrFun h ⟨_,m⟩
    change ∑ y, f.val y * S.word (S.τ ∘ x.val) y=0 at t
    rw [S.pair_read] at t
    exact (mul_eq_zero.mp t).resolve_left (S.scale_ne _)
  intro h
  funext g
  change (∑ y, f.val y * g.val y)=0
  have z (x : B → I) (m : total S.τ x ∈ S.charges F) :
      ∑ y, f.val y * S.word x y=0 := by
    let v := S.τ ∘ x
    have r : S.τ ∘ v=x := funext fun a => S.inv _
    have a : S.read v f.val=0 := by
      by_contra k
      exact k (congrFun h ⟨v,supported f.property k,by rw [cancel _ S.inv,neg_neg];exact m⟩)
    have e := S.pair_read v f.val
    rwa [r,a,mul_zero] at e
  rw [← S.expand g.val]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  by_cases k : S.read x g.val=0
  · simp [k]
  simp_rw [mul_left_comm (f.val _)]
  rw [← Finset.mul_sum,z _ (supported g.property k),mul_zero]

theorem Projectors.connection_rank (p : S.Projectors F) (B : Type)
    [Fintype B] [DecidableEq B] :
    Module.finrank ℂ (on F B ⧸ LinearMap.ker (probe F B)) = Nat.card (S.Keys F B) := by
  rw [p.radical,(LinearMap.quotKerEquivOfSurjective _ p.onto).finrank_eq,
    Module.finrank_pi,Nat.card_eq_fintype_card]

end Holant.Framework.Letters
