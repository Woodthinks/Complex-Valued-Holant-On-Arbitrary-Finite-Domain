import Holant.ResidueSplitCenter
import Mathlib.Data.Matrix.Basis

/-! The simple factors of the geometric algebra are labeled by its
primitive central idempotents. An automorphism acts on the labels
without a choice of matrix units. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix
open scoped Classical

def CentralAtom {A : Type} [Ring A] (a : A) : Prop :=
  (∀ z, Commute a z) ∧ a * a = a ∧ a ≠ 0 ∧
    ∀ z, (∀ w, Commute z w) → z * z = z → z * a = z → z = 0 ∨ z = a

theorem centralAtom_map {A B : Type} [Ring A] [Ring B] (e : A ≃+* B) {a : A}
    (h : CentralAtom a) : CentralAtom (e a) := by
  refine ⟨?_,by rw [← map_mul,h.2.1],fun he => h.2.2.1 (e.injective (he.trans (map_zero e).symm)),?_⟩
  · intro z
    obtain ⟨z,rfl⟩ := e.surjective z
    exact (h.1 z).map e
  · intro z hz hi hs
    obtain ⟨z,rfl⟩ := e.surjective z
    have hc (w : A) : Commute z w := e.injective (by simpa only [map_mul] using (hz (e w)).eq)
    have hI : z * z = z := e.injective (by simpa only [map_mul] using hi)
    have hS : z * a = z := e.injective (by simpa only [map_mul] using hs)
    rcases h.2.2.2 z hc hI hS with rfl | rfl
    · exact Or.inl (map_zero e)
    · exact Or.inr rfl

variable {I K : Type} [Field K] {B : I → Type} [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (B i)]

theorem central_component (z : ∀ i, Matrix (B i) (B i) K)
    (hz : ∀ w, Commute z w) (i : I) : ∃ c, Matrix.scalar (B i) c = z i := by
  apply Matrix.mem_range_scalar_iff_commute_single'.mpr
  intro j k
  let m : Matrix (B i) (B i) K := Matrix.single j k 1
  let t : ∀ i, Matrix (B i) (B i) K := Pi.single i m
  have u := congrFun (hz t).eq i
  change z i * t i = t i * z i at u
  change m * z i = z i * m
  simpa only [t, Pi.single_eq_same] using u.symm

variable [∀ i, Nonempty (B i)]

private theorem scalar_injective (i : I) : Function.Injective
    (Matrix.scalar (B i) : K →+* Matrix (B i) (B i) K) := by
  let x : B i := Classical.choice inferInstance
  intro a b h
  simpa only [Matrix.scalar_apply, Matrix.diagonal_apply_eq] using
    congrArg (fun M : Matrix (B i) (B i) K => M x x) h

private theorem central_idem_component (z : ∀ i, Matrix (B i) (B i) K)
    (hz : ∀ w, Commute z w) (hi : z * z = z) (i : I) : z i = 0 ∨ z i = 1 := by
  obtain ⟨c,rfl_eq⟩ := central_component z hz i
  have he := congrFun hi i
  change z i * z i = z i at he
  rw [← rfl_eq, ← map_mul] at he
  have hc := scalar_injective i he
  have h0 : c * (c - 1) = 0 := by rw [mul_sub, mul_one, hc, sub_self]
  rcases mul_eq_zero.mp h0 with h | h
  · exact Or.inl (by rw [← rfl_eq, h, map_zero])
  · exact Or.inr (by rw [← rfl_eq, sub_eq_zero.mp h, map_one])

theorem centralAtom_single (i : I) : CentralAtom (Pi.single i 1 : ∀ i, Matrix (B i) (B i) K) := by
  let a : ∀ i, Matrix (B i) (B i) K := Pi.single i 1
  have eq_i : a i = 1 := Pi.single_eq_same _ _
  have eq_j (j : I) (h : j ≠ i) : a j = 0 := Pi.single_eq_of_ne h _
  refine ⟨fun z => funext fun j => ?_,funext fun j => ?_,fun hn => ?_,?_⟩
  · change a j * z j = z j * a j
    by_cases eq : j = i
    · subst j; rw [eq_i,one_mul,mul_one]
    · rw [eq_j j eq,zero_mul,mul_zero]
  · change a j * a j = a j
    by_cases eq : j = i
    · subst j; rw [eq_i,one_mul]
    · rw [eq_j j eq,zero_mul]
  · apply one_ne_zero (α := Matrix (B i) (B i) K)
    exact eq_i.symm.trans (congrFun hn i)
  · intro z hz hi hs
    have h0 (j : I) (he : j ≠ i) : z j = 0 := by
      have ej := congrFun hs j
      change z j * a j = z j at ej
      rw [eq_j j he,mul_zero] at ej
      exact ej.symm
    rcases central_idem_component z hz hi i with h | h
    · exact Or.inl (funext fun j => by by_cases eq : j = i <;> first | exact eq ▸ h | exact h0 j eq)
    · refine Or.inr (funext fun j => ?_)
      by_cases eq : j = i
      · subst j; exact h.trans eq_i.symm
      · exact (h0 j eq).trans (eq_j j eq).symm

theorem centralAtom_exists_single {z : ∀ i, Matrix (B i) (B i) K} (h : CentralAtom z) :
    ∃ i, z = Pi.single i 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h.2.2.1
  have hi1 := (central_idem_component z h.1 h.2.1 i).resolve_left hi
  let a : ∀ i, Matrix (B i) (B i) K := Pi.single i 1
  have hat : CentralAtom a := centralAtom_single i
  have he : a * z = a := by
    funext j
    change a j * z j = a j
    by_cases e : j = i
    · subst j; rw [hi1,mul_one]
    · rw [show a j = 0 from Pi.single_eq_of_ne e _,zero_mul]
  exact ⟨i,((h.2.2.2 a hat.1 hat.2.1 he).resolve_left hat.2.2.1).symm⟩

end Holant.Oracle.Chart.Transfer
