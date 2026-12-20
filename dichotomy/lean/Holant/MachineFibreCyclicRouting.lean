import Holant.MachineFibreTerminalClear
import Holant.MachineRouteNativeActualModel
import Holant.MachineBlockFibres

/-! Registered arcs can occur on a numerical all-pure return outside
    the compact book. They never move into the compact book. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Transfer.ActualVisits
open Matrix Tour ClassicalSum.Cycle ClassicalSum.Cycle.Transition
open scoped Classical

variable {X I L : Type} [Field L] {m n b r : ℕ}
  {D : Local X I n b r L} {G : Guide n b} {x : X}
  (A : ActualVisits D G x) (P : Pairing m) (e : Fin m ↪o Fin n)

structure CyclicRouting where
  rule : Guide.Rule n b
  active : Station n b → Prop
  representative : G.Representative rule
  predictable : Guide.Predictable rule active
  starting : ∀ s,active (End.onWires e s,A.label (End.onWires e s))
  legal : ∀ s t,A.pure s t → rule (s,A.label s) (t,A.label t)
  carries : ∀ s t,A.pure s t → (s.1 ∈ Set.range e ↔ t.1 ∈ Set.range e)
  next : ∀ s t,A.pure (End.onWires e s) t ↔ End.onWires e (P.advance s) = t

namespace CyclicRouting

variable {A P e} (H : A.CyclicRouting P e) {K : Type} [Field K] {d : ℕ}
  (f : K →+* L) (N : End m → Matrix (Fin d) (Fin d) K) (hd : (d : L) ≠ 0)

def native : NativeActual D G x (P.extend e) (extendCoefficients e f N) :=
  A.attachPairing P e f N hd H.rule H.active H.representative H.predictable H.starting H.legal
    H.next (fun s _ => extendCoefficients e f N s) (fun s => extendCoefficients_on e f N s)
    (fun p _ _ off pure => by
      have outside (i : Fin (p.steps+1)) : (p.position i).1 ∉ Set.range e := by
        induction i using Fin.induction with
        | zero => exact off
        | succ i ih =>
          have hi := (H.carries _ _ (pure i.castSucc)).not.mp ih
          have eq : finRotate (p.steps+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
          rwa [eq] at hi
      have one (i : Fin (p.steps+1)) : extendCoefficients e f N (p.position i) = 1 := by
        rw [extendCoefficients,dite_eq_right (mt (End.onWires_range e (p.position i)).mp (outside i))]
      simp only [one,List.ofFn_const,List.prod_replicate,one_pow,Matrix.trace_one,Fintype.card_fin]
      exact hd)

theorem trace (π : Equiv.Perm (Fin r × Fin r))
    (registered : ∀ p : Tour.Path n,p.Proper → G.Permits p → (p.position 0).1 ∉ Set.range e →
      (∀ i,A.pure (p.position i) (p.position (finRotate _ i))) →
      partialTrace ((A.returnBox p).submatrix π π) ≠ 0)
    (compare : ∀ q : Tour.Path m,q.Proper → q.Follows P → G.Permits (q.onWires e) →
      (partialTrace ((A.returnBox (q.onWires e)).submatrix π π) ≠ 0 ↔ Guide.trace N q ≠ 0)) :
    (H.native f N hd).NativeTrace π := by
  let R := H.native f N hd
  intro p hp permit
  by_cases pure : ∀ i,R.pureAt p i
  · by_cases inside : (p.position 0).1 ∈ Set.range e
    case neg =>
      exact iff_of_true (registered p hp permit inside pure)
        (R.registered p hp permit (fun active => inside active.1))
    have active : R.activeAt (p.position 0) := ⟨inside,rfl⟩
    have follows := R.follows active pure
    obtain ⟨q,hq,hf,rfl⟩ := Tour.Path.project e follows hp (P.extend_advance e) inside
    have eq := (R.test_coefficients active follows).2
    change partialTrace ((A.returnBox (q.onWires e)).submatrix π π) ≠ 0 ↔
      ((∀ i,R.pureAt (q.onWires e) i) → (List.ofFn (R.coefficients (q.onWires e))).prod.trace ≠ 0)
    rw [eq,compare q hq hf permit]
    change Guide.trace N q ≠ 0 ↔
      ((∀ i,R.pureAt (q.onWires e) i) → Guide.trace (extendCoefficients e f N) (q.onWires e) ≠ 0)
    rw [extendCoefficients_trace,map_ne_zero_iff _ f.injective]
    exact ⟨fun h _ => h,fun h => h pure⟩
  · exact ⟨fun _ h => (pure h).elim,fun _ => R.reset_test π permit pure⟩

end CyclicRouting
end Holant.Oracle.Transfer.ActualVisits
