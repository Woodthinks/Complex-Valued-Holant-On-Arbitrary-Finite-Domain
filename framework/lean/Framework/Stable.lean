import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Complex.Basic

/-! An elementary construction of the stable projector and Drazin inverse,
valid also for singular, non-semisimple transfers. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Holant.Framework.Chain
open Submodule

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def tailSpan (w : ℕ → V) (n : ℕ) : Submodule ℂ V :=
  span ℂ (w '' Set.Ici n)

theorem tail_mem (w : ℕ → V) {n m : ℕ} (h : n ≤ m) : w m ∈ tailSpan w n :=
  subset_span ⟨m,h,rfl⟩

theorem stabilizes [FiniteDimensional ℂ V] (w : ℕ → V) (b : ℕ) :
    ∃ n ≥ b, tailSpan w n = tailSpan w (n+n+1) := by
  let f : ℕ →o (Submodule ℂ V)ᵒᵈ :=
    ⟨fun n => OrderDual.toDual (tailSpan w n),fun _ _ h =>
      span_mono (Set.image_mono (Set.Ici_subset_Ici.mpr h))⟩
  obtain ⟨n,e⟩ := IsArtinian.monotone_stabilizes f
  exact ⟨n+b,by omega,(e (n+b) (by omega)).symm.trans (e (n+b+(n+b)+1) (by omega))⟩

variable {R : Type} [Ring R] [Algebra ℂ R]

/-- The inverse is supported on the stable summand. Its span premise
ensures commutation and kills the nilpotent summand. -/
structure Stable (T U : R) (n : ℕ) : Prop where
  pos : 0 < n
  support : U ∈ tailSpan (T ^ ·) n
  cancel : U * T ^ (n+1) = T ^ n

theorem exists_stable [FiniteDimensional ℂ R] (T : R) :
    ∃ n, ∃ U, Stable T U n := by
  obtain ⟨n,hn,e⟩ := stabilizes (T ^ ·) 1
  let S := tailSpan (T ^ ·) n
  let L := LinearMap.mulRight ℂ (T^(n+1))
  have t : T^n ∈ tailSpan (T ^ ·) n := tail_mem (T ^ ·) le_rfl
  rw [e] at t
  have le : tailSpan (T ^ ·) (n+n+1) ≤ S.map L := by
    apply span_le.mpr
    rintro _ ⟨m,hm,rfl⟩
    change n+n+1 ≤ m at hm
    refine ⟨T^(m-(n+1)),tail_mem (T ^ ·) (by omega),?_⟩
    change T^(m-(n+1)) * T^(n+1) = T^m
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  obtain ⟨U,hu,eu⟩ := le t
  exact ⟨n,U,hn,hu,eu⟩

namespace Stable
variable {T U : R} {n : ℕ} (h : Stable T U n)
include h

theorem comm : Commute U T := by
  have aux (A : R) (ha : A ∈ tailSpan (T ^ ·) n) : Commute A T := by
    induction ha using span_induction with
    | mem x hx =>
      obtain ⟨k,_,rfl⟩ := hx
      exact (Commute.refl T).pow_left k
    | zero => exact Commute.zero_left _
    | add _ _ _ _ e f => exact e.add_left f
    | smul a _ _ e => exact e.smul_left a
  exact aux U h.support

theorem acts {k : ℕ} (hk : n ≤ k) : (U*T) * T^k = T^k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add,← mul_assoc,mul_assoc U,← pow_succ',h.cancel]

theorem acts_self : U*T*U = U := by
  have aux (A : R) (ha : A ∈ tailSpan (T ^ ·) n) : U*T*A = A := by
    induction ha using span_induction with
    | mem x hx =>
      obtain ⟨k,hk,rfl⟩ := hx
      exact h.acts hk
    | zero => rw [mul_zero]
    | add _ _ _ _ e f => rw [mul_add,e,f]
    | smul a _ _ e => rw [mul_smul_comm,e]
  exact aux U h.support

theorem idempotent : (U*T)*(U*T) = U*T := by
  rw [← mul_assoc,h.acts_self]

theorem cancel_many (j : ℕ) {k : ℕ} (hk : n ≤ k) : U^j * T^(k+j) = T^k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,mul_assoc,Nat.add_succ,pow_succ',← mul_assoc U T,
      h.acts (k := k+j) (by omega),ih]

theorem recover {k : ℕ} (hk : n ≤ k) : U^(k+1) * T^k = U := by
  have aux (j : ℕ) (hj : 0 < j) : U^(j+1) * T^j = U := by
    induction j, hj using Nat.le_induction with
    | base => rw [pow_two,pow_one,mul_assoc,h.comm.eq,← mul_assoc,h.acts_self]
    | succ j _ ih =>
      rw [pow_succ',pow_succ T,mul_assoc,← mul_assoc (U^(j+1)),ih,
        h.comm.eq,← mul_assoc,h.acts_self]
  exact aux k (h.pos.trans_le hk)

end Stable
end Holant.Framework.Chain
