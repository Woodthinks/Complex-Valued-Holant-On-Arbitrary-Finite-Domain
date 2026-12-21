import Holant.Covers
import Mathlib.Analysis.Complex.Basic

/-! The two-loop orbit and its ordinary topological closure. The two ends
carry contragredient matrices. No complex conjugation enters a wire pairing. -/

set_option autoImplicit false
noncomputable section
namespace Holant

abbrev Four (D : Type) := (Port → D) → ℂ

/-- Coordinates of a matrix and its inverse transpose. -/
structure Gauge (D : Type) [Fintype D] [DecidableEq D] where
  direct : D → D → ℂ
  dual : D → D → ℂ
  pair : ∀ u v, ∑ i, direct i u * dual i v = if u = v then 1 else 0
  pair' : ∀ u v, ∑ i, direct u i * dual v i = if u = v then 1 else 0

namespace Gauge
variable {D S : Type} [Fintype D] [DecidableEq D]

def identity : Gauge D where
  direct i j := if i = j then 1 else 0
  dual i j := if i = j then 1 else 0
  pair := by intro u v; simp [eq_comm]
  pair' := by intro u v; simp

variable (g : Bool → Gauge D)

def kernel (p : Port) : D → D → ℂ :=
  if p.2 then (g p.1).dual else (g p.1).direct

def act (T : Four D) (x : Port → D) : ℂ :=
  ∑ y : Port → D, T y * ∏ p, kernel g p (x p) (y p)

theorem act_identity (T : Four D) : act (fun _ => identity) T = T := by
  funext x
  have hk (p : Port) (a b : D) :
      kernel (fun _ => identity) p a b = if a = b then 1 else 0 := by
    simp [kernel, identity]
  simp only [act, hk, Fintype.prod_ite_zero, Finset.prod_const_one, ← funext_iff]
  simp

open Wiring
variable [Fintype S] [DecidableEq S] (σ : Bool → Equiv.Perm S)

def factor (y : S → Port → D) (s : S) (a : Bool) (i : D) : ℂ :=
  (g a).direct i (y s (a,false)) *
    (g a).dual i (y ((σ a).symm s) (a,true))

omit [DecidableEq S] in
theorem regroup (x : S → Bool → D) (y : S → Port → D) :
    (∏ s, ∏ p, kernel g p (boundary σ x s p) (y s p)) =
    ∏ s, ∏ a, factor g σ y s a (x s a) := by
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, kernel, boundary, route,
    factor, Bool.false_eq_true, ↓reduceIte, Equiv.refl_apply, Finset.prod_mul_distrib]
  have he (a : Bool) :
      (∏ s, (g a).dual (x (σ a s) a) (y s (a,true))) =
      ∏ s, (g a).dual (x s a) (y ((σ a).symm s) (a,true)) := by
    apply Fintype.prod_equiv (σ a)
    intro s
    simp
  rw [he true, he false]
  ring

def read (y : S → Port → D) (s : S) (a : Bool) := y s (a,false)

omit [Fintype D] [DecidableEq D] [Fintype S] [DecidableEq S] in
theorem consistent (y : S → Port → D) :
    (∀ s a, y s (a,false) = y ((σ a).symm s) (a,true)) ↔
      boundary σ (read y) = y := by
  constructor
  · intro h
    funext s p
    rcases p with ⟨a,_|_⟩
    · rfl
    · simpa [boundary, read, route] using h (σ a s) a
  · intro h s a
    have e := congrFun (congrFun h ((σ a).symm s)) (a,true)
    simpa [boundary, read, route] using e

theorem contract (y : S → Port → D) :
    (∑ x : S → Bool → D, ∏ s, ∏ p, kernel g p (boundary σ x s p) (y s p)) =
    ∑ x : S → Bool → D, if boundary σ x = y then (1 : ℂ) else 0 := by
  rw [Fintype.sum_eq_single (f := fun x => if boundary σ x = y then (1 : ℂ) else 0)
      (read y) (by
        intro x hx
        split
        · next e =>
            apply (hx _).elim
            rw [← e]
            rfl
        · rfl)]
  simp only [regroup]
  have h : (∑ x : S → Bool → D, ∏ s, ∏ a, factor g σ y s a (x s a)) =
      ∏ s, ∏ a, ∑ i, factor g σ y s a i := by
    simp only [Fintype.prod_sum]
  rw [h]
  simp only [factor, pair, Fintype.prod_ite_zero, Finset.prod_const_one, consistent]

theorem cover_invariant (T : Four D) : coverSum σ (act g T) = coverSum σ T := by
  unfold coverSum act
  simp only [Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, contract]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp

theorem value_invariant (T : Four D) (c : Cover) :
    c.value (act g T) = c.value T := by
  rw [Cover.value_eq_sum, Cover.value_eq_sum, cover_invariant]

def orbit (T : Four D) : Set (Four D) := Set.range (fun h => act h T)

theorem mem_closure (T : Four D) : T ∈ closure (orbit T) :=
  subset_closure ⟨fun _ => identity, act_identity T⟩

omit [DecidableEq D] in
theorem value_continuous (c : Cover) : Continuous (fun T : Four D => c.value T) := by
  unfold Cover.value
  apply continuous_finsetSum
  intro a _
  apply continuous_finsetSum
  intro b _
  apply continuous_finsetProd
  intro j _
  exact continuous_apply _

theorem closure_invariant {T U : Four D} (h : U ∈ closure (orbit T)) (c : Cover) :
    c.value U = c.value T := by
  have hs : IsClosed {X : Four D | c.value X = c.value T} :=
    isClosed_eq (value_continuous c) continuous_const
  apply closure_minimal (s := orbit T) _ hs h
  rintro _ ⟨u,rfl⟩
  exact value_invariant u T c

end Gauge
end Holant
