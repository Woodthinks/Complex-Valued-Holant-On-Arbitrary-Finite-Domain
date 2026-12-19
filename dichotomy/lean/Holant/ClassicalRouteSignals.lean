import Holant.ClassicalRouteRegisters
import Holant.ClassicalRouteTerminal

/-!
# The local tests of a physical route

The physical tuple and the two consecutive prefix labels are read
on independent registers. A read can use the same physical incidence
many times. Every nonterminal predicate is obtained by taking the
support of an ordinary complex gate before reduction.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum ClassicalSum.Cycle Oracle.Transfer
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Transition Display Lists
attribute [local instance] tupleSort Family.tupleEq Catalog.occupiedTuple

variable {α D X σ I O K : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D]
  [Nonempty D] {G : Bundle α} {S : Set (Gate G D)}
  {b d : ℕ} {A : Schedule X b d ℂ}
  {L : Lists S A} {D' : σ → Type} [∀ u, Fintype (D' u)] [Fintype I] [DecidableEq I]
  {s : I → σ} [CommRing O] [Field K]

structure Observes (W : Catalog S D') (s : I → σ) (M : Menus L) (x : Tuple D' s → X)
    (t : ∀ i, Tuple D' s → A.Label i) : Prop where
  start : Reads S (W.place s) (W.sectors s) M.start.P M.start.E (fun a => M.start.take (x a))
  visit : ∀ i, Reads S (W.place s) (W.sectors s) (M.visit i).P (M.visit i).E
    (fun a => (M.visit i).take (x a))
  read : ∀ i, Reads S (W.place s) (W.sectors s) (records (L.site 0) (L.site i))
    (record (payload A i)) (t i)

namespace Observes

variable {W : Catalog S D'} {M : Menus L} {x : Tuple D' s → X} {t : ∀ i, Tuple D' s → A.Label i}
  (h : Observes W s M x t)
  (H : Physical S) (φ : O →+* ℂ) (ρ : O →+* K)

include h

theorem first : ((W.family H).integral φ).Realizes ρ s
    {a | A.run.test.start (x a) (t 0 a) = true} := by
  obtain ⟨k,g⟩ := M.opening H
  have he := W.binary H M.start.code k.code h.start (h.read 0) g
  refine W.support φ ρ H he ?_
  intro a
  change decide (A.enter (x a) = some (A.key 0 (t 0 a))) = true ↔
    initial _ _ (M.start.take (x a)) (t 0 a) ≠ 0
  rw [decide_eq_true_eq]
  have ht : ∀ z, M.start.key (M.start.take (x a)) = some z → A.Reaches 0 z :=
    fun z hz => (M.start_iff z).mpr ⟨_,hz⟩
  have hr := L.read_iff M.compatible ht (t 0 a)
  simp only [initial,indicator]
  rw [← M.start.eval]
  by_cases b : M.start.key (M.start.take (x a)) = some (A.key 0 (t 0 a))
  · rw [ite_eq_left (hr.mpr b)]
    exact iff_of_true b one_ne_zero
  rw [ite_eq_right (mt hr.mp b)]
  exact iff_of_false b (fun h => h rfl)

theorem next (i : Fin A.steps) :
    ((W.family H).integral φ).Realizes ρ s
      {a | A.run.test.transition i (x a) (t i.castSucc a) (t i.succ a) = true} := by
  have k := M.prefixNamed H i.castSucc
  obtain ⟨l,g⟩ := M.successor H i k
  have he := W.ternary H (M.visit i).code k.code l.code
    (h.visit i) (h.read _) (h.read _) g
  refine W.support φ ρ H he ?_
  intro a
  let r := ((M.visit i).take (x a), t i.castSucc a)
  change decide ((A.action i (x a)).bind (attach (A.key i.castSucc (t i.castSucc a))) =
    some (A.key i.succ (t i.succ a))) = true ↔
      initial (fun p => Route.read (M.extended i p)) (payload A i.succ) r (t i.succ a) ≠ 0
  rw [decide_eq_true_eq,← (M.visit i).eval]
  have ht : ∀ z, M.extended i r = some z → A.Reaches i.succ z :=
    fun z hz => (M.extend_iff i z).mpr ⟨_,hz⟩
  have hr := L.read_iff M.compatible ht (t i.succ a)
  simp only [initial,indicator]
  by_cases b : M.extended i r = some (A.key i.succ (t i.succ a))
  · rw [ite_eq_left (hr.mpr b)]
    exact iff_of_true b one_ne_zero
  rw [ite_eq_right (mt hr.mp b)]
  exact iff_of_false b (fun h => h rfl)

end Observes

end Route

end Holant.Pauli

