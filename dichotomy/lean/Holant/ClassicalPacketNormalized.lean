import Holant.ClassicalPacketLineTrace
import Holant.ClassicalRouteSharedComparison

/-! The ratio of two physical observables may have a residue even
when the individual observables have no integral normalization.
A guard restricts the required lifts to the matching sector. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
noncomputable section

namespace Holant.ClassicalSum.Family
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq

variable {σ I K : Type} {L : σ → Type} [∀ t,Fintype (L t)] [Fintype I]
  [Field K] {s : I → σ} (C : Family L)

theorem all_guards {J : Type} [Fintype J]
    (T : J → Tuple L s → Prop) [∀ j,DecidablePred (T j)]
    (test : ∀ j,C.has s (fun x => if T j x then 1 else 0)) :
    C.has s (fun x => if ∀ j,T j x then 1 else 0) := by
  have sub (u : Finset J) :
      C.has s (fun x => if ∀ j ∈ u,T j x then 1 else 0) := by
    induction u using Finset.induction_on with
    | empty => simpa using C.one s
    | insert j u _ ih =>
      have h := C.mul (test j) ih
      have eq : (fun x => (if T j x then (1 : ℂ) else 0) *
          (if ∀ i ∈ u,T i x then 1 else 0)) =
          fun x => if ∀ i ∈ insert j u,T i x then 1 else 0 := by
        funext x
        by_cases e : T j x <;> simp [e]
      rw [← eq]
      exact h
  simpa using sub Finset.univ

theorem residue_guarded_ratio (ν : Descent.Place K)
    (T : Tuple L s → Prop) [DecidablePred T]
    (a b : Tuple L s → ℂ) (value : Tuple L s → K)
    (guarded : C.has s (fun x => if T x then 1 else 0))
    (num : C.has s a) (den : C.has s b)
    (zero : ∀ x,¬ T x → value x = 0)
    (live : ∀ x,T x → ∃ u : ν.A,ν.A.subtype u = a x / b x ∧ ν.reduce u = value x) :
    C.residue ν.A.subtype ν.reduce s value := by
  have lift (x : Tuple L s) : ∃ u : ν.A,
      ν.A.subtype u = (if T x then (1 : ℂ) else 0) * (a x * (b x)⁻¹) ∧
      ν.reduce u = value x := by
    by_cases hx : T x
    · simpa only [ite_eq_left hx,one_mul,div_eq_mul_inv] using live x hx
    · exact ⟨0,by simp [hx],by simp [zero x hx]⟩
  choose u top reduced using lift
  refine ⟨u,?_,(funext reduced).symm⟩
  change C.has s (ν.A.subtype ∘ u)
  rw [show ν.A.subtype ∘ u = _ from funext top]
  exact C.mul guarded (C.mul num (C.reciprocal den))

end Holant.ClassicalSum.Family

namespace Holant.Oracle.Routing.Panel
open Pauli Pauli.Display ClassicalSum Cook.Directed
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq Pauli.Route.sumFintype

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)} {w : ℕ} (P : Panel w)
  (U : Catalog S P.physicalLetters) (V : Catalog S P.lineLetters) (W : Catalog S P.prefixLetters)
  (H : Pauli.Physical S)

theorem line_agreement_complex (i : P.lines.I) (j : P.inputs.I)
    (tag : P.lineLetters i → P.physicalLetters j)
    (read : Reads S (V.P i) (V.E i) (U.P j) (U.E j) tag)
    (T : P.row → Prop) [DecidablePred T]
    (test : ∀ x,T x ↔ tag (Layout.lines x i) = Layout.physical x j) :
    (P.sharedFamily U V W H).has (Layout.sorts P.U.sort P.V.sort P.W.sort)
      (fun x => if T x then 1 else 0) := by
  let A := P.sharedCatalog U V W
  have eq : (fun x => if T x then (1 : ℂ) else 0) = fun x : P.row =>
      @ite ℂ (tag (Layout.lines x i) = Layout.physical x j)
        (instDecidableEqFin (P.size (.inl j)).val (tag (Layout.lines x i)) (Layout.physical x j)) 1 0 := by
    funext x
    by_cases h : T x
    · rw [ite_eq_left h,ite_eq_left ((test x).mp h)]
    · rw [ite_eq_right h,ite_eq_right (mt (test x).mpr h)]
  rw [eq]
  exact (A.family H).has_in_withPins <| A.displayed H <| A.agreement_at H
    (Layout.sorts P.U.sort P.V.sort P.W.sort) (.inr (.inl i)) (.inl j) tag read

end Holant.Oracle.Routing.Panel
