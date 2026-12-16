import Holant.Orders
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Removing a sampling period from a matrix orbit. The argument works
with Jordan blocks. A collision of distinct eigenvalues under powering is
the only obstruction on an invertible operator. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Interpolation
namespace Orbit

open Module
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {T : Module.End ℂ V} {a b : ℂ} {v : V} {n : ℕ}

def Root (T : Module.End ℂ V) (a : ℂ) : Prop := ∃ v, v ≠ 0 ∧ T v = a • v

def Separated (T : Module.End ℂ V) (n : ℕ) : Prop :=
  ∀ a b, Root T a → Root T b → a ^ n = b ^ n → a = b

theorem pow_vec (h : T v = a • v) (k : ℕ) : (T^k) v = a^k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',End.mul_apply,ih,map_smul,h,smul_smul,pow_succ]

theorem invariant_eigen [FiniteDimensional ℂ V] (T : Module.End ℂ V)
    (P : Submodule ℂ V) (hv : v ∈ P) (hne : v ≠ 0) (h : ∀ x ∈ P, T x ∈ P) :
    ∃ (a : ℂ) (w : V), w ∈ P ∧ w ≠ 0 ∧ T w = a • w := by
  let : Nontrivial P := ⟨⟨⟨v,hv⟩,0,fun e => hne (congrArg Subtype.val e)⟩⟩
  obtain ⟨a,ha⟩ := End.exists_eigenvalue (T.restrict h)
  obtain ⟨w,hw⟩ := ha.exists_hasEigenvector
  exact ⟨a,w,w.property,fun e => hw.2 (Subtype.ext e),congrArg Subtype.val hw.apply_eq_smul⟩

def divided (T : Module.End ℂ V) (a : ℂ) : ℕ → Module.End ℂ V
  | 0 => 0
  | k+1 => T^k + a • divided T a k

theorem divided_apply (T : Module.End ℂ V) (a : ℂ) (k : ℕ) (x : V) :
    divided T a k (T x - a • x) = (T ^ k) x - a^k • x := by
  induction k with
  | zero => simp [divided]
  | succ k ih =>
    rw [divided,LinearMap.add_apply,LinearMap.smul_apply,ih,map_sub,map_smul,← End.mul_apply,
      ← pow_succ, pow_succ' a, mul_smul,smul_sub]
    abel

theorem divided_commute (T : Module.End ℂ V) (a : ℂ) (k : ℕ) (x : V) :
    divided T a k (T x) = T (divided T a k x) := by
  induction k with
  | zero => simp [divided]
  | succ k ih =>
    rw [divided,LinearMap.add_apply,LinearMap.smul_apply,ih,LinearMap.add_apply,
      LinearMap.smul_apply,map_add,map_smul,← End.mul_apply (T^k),← pow_succ,pow_succ' T,End.mul_apply]

theorem divided_eigen (h : T v = a • v) (k : ℕ) :
    divided T a (k+1) v = (((k+1 : ℕ) : ℂ) * a^k) • v := by
  induction k with
  | zero => simp [divided]
  | succ k ih =>
    rw [divided,LinearMap.add_apply,LinearMap.smul_apply,ih,pow_vec h,smul_smul,← add_smul]
    congr 1
    push_cast
    ring

theorem eigen_lift [FiniteDimensional ℂ V] (hn : 0 < n) (hs : Separated T n)
    (hi : Function.Injective T) (hv : v ≠ 0) (h : (T^n) v = b • v) :
    ∃ a : ℂ, T v = a • v := by
  let P := (T^n).eigenspace b
  have hp (x : V) : x ∈ P ↔ (T^n) x = b • x := End.mem_eigenspace_iff
  have ht : ∀ x ∈ P, T x ∈ P := by
    intro x hx
    rw [hp,← End.mul_apply,← pow_succ,pow_succ',End.mul_apply,(hp x).mp hx,map_smul]
  obtain ⟨a,w,hw,hw0,ha⟩ := invariant_eigen T P ((hp v).mpr h) hv ht
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hw0 (hi (by rw [ha,zero_smul,map_zero]))
  have hb : a ^ n = b := (smul_left_injective ℂ hw0)
    ((pow_vec ha n).symm.trans ((hp w).mp hw))
  refine ⟨a,?_⟩
  by_contra hh
  let Q := P ⊓ LinearMap.ker (divided T a n)
  have hq : T v - a • v ∈ Q := by
    refine ⟨P.sub_mem (ht v ((hp v).mpr h)) (P.smul_mem a ((hp v).mpr h)),?_⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,divided_apply,h,hb,sub_self]
  have hq' : ∀ x ∈ Q, T x ∈ Q := by
    intro x hx
    refine ⟨ht x hx.1,?_⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,divided_commute,LinearMap.mem_ker.mp hx.2,map_zero]
  obtain ⟨c,z,hz,hz0,hc⟩ := invariant_eigen T Q hq (sub_ne_zero.mpr hh) hq'
  have hc' : c ^ n = b := (smul_left_injective ℂ hz0)
    ((pow_vec hc n).symm.trans ((hp z).mp hz.1))
  have e := hs a c ⟨w,hw0,ha⟩ ⟨z,hz0,hc⟩ (hb.trans hc'.symm)
  subst c
  have hd := LinearMap.mem_ker.mp hz.2
  obtain _|k := n
  · omega
  rw [divided_eigen hc] at hd
  exact (smul_ne_zero (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k) (pow_ne_zero _ ha0)) hz0) hd

end Orbit
end Holant.Interpolation
