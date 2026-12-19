import Holant.MachineRoutePoweredTrace
import Holant.ClassicalRouteMoment
import Holant.ClassicalSignal

/-! Rewire the available double display before taking its powered
partial trace. The rewiring reverses a paired boundary while keeping
the controlling prefix register and the physical incidences fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli.Route

open Matrix Channel Cook.Directed ClassicalSum ClassicalSum.Cycle Conditional Display
open Oracle.Chart.Transfer (regroup regroupMap Doubled powered_native_terminal)
open scoped Classical Kronecker

variable {C D X A I : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Bundle C} {S : Set (Gate G D)}
  [Fintype I] [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
  {U : Placement C D A} {Q : Placement C D X} {E : I → Op A}
  {M : I → Map (X × X) (X × X)}

omit [DecidableEq D] [Nonempty D] [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] in
theorem regroup_available (h : Available S U E (Physical.matrices Q).dual (Physical.matrices Q) M) :
    Available S U E (Q.pair Q).dual (Q.pair Q) (fun i => regroupMap (M i)) := by
  unfold Available at h ⊢
  rw [Physical.matrices, Physical.dual_pair, Conditional.double_dual] at h
  rw [Physical.dual_pair]
  have a := ((same U).parallel (interleave Q.dual Q Q Q.dual).inverse).move h
  have b := (assoc U (Q.dual.pair Q) (Q.pair Q.dual)).move a
  have c := b.reverse
  rw [Physical.dual_pair, Conditional.double_dual] at c
  have d := (assoc U (Q.dual.pair Q) (Q.dual.pair Q)).inverse.move c
  have e := ((same U).parallel (interleave Q.dual Q.dual Q Q)).move d
  refine Eq.mp (congrArg ((U.pair ((Q.dual.pair Q.dual).pair (Q.pair Q))).Allows S) ?_) e
  ext ⟨u,⟨a,b⟩,⟨c,d⟩⟩ ⟨v,⟨e,f⟩,⟨g,h⟩⟩
  (simp only [Matrix.submatrix_apply,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply,
    Register.reverseLast,Register.control,Matrix.of_apply,Matrix.sum_apply,Matrix.kronecker_apply,
    fold,regroupMap]; rfl)

theorem regroup_power_available (H : Physical S) (code : Code S U E)
    (h : Available S U E (Physical.matrices Q).dual (Physical.matrices Q) M) {m : ℕ} (hm : 0 < m) :
    U.Allows S (diag E (fun i => gate m (regroupMap (M i)))) :=
  gate_realized H code (regroup_available h) hm

attribute [local instance] tupleSort Family.tupleEq Catalog.occupiedTuple

variable {σ J O K : Type} {L : σ → Type} [∀ z,Fintype (L z)] [Fintype J] [DecidableEq J]
  [CommRing O] [Field K] [Fintype K] {φ : O →+* ℂ} {ρ : O →+* K}
  {s : J → σ} {x : Tuple L s → I} {B : Type}
  {src dst : I → B} {P : B → Matrix X X K} {T : I → MapOn (X × X) K} {N : I → MapOn X K}

theorem terminal_from_available_moment (W : Catalog S L) (H : Physical S) (code : Code S U E)
    (read : Reads S (W.place s) (W.sectors s) U E x)
    {u : I → ℂ} {v : I → K} (physical : U.Allows S (diag E u)) {wins : I → Prop}
    (moments : ∀ i, ∃ z : O, φ z = u i ∧ ρ z = v i)
    (test : ∀ i, v i ≠ 0 ↔ wins i) :
    ((W.family H).integral φ).Realizes ρ s {y | wins (x y)} := by
  choose f hf hρ using moments
  have h := W.signal H code read physical
  have t : ((W.family H).integral φ).has s (f ∘ x) := by
    change (W.family H).has s (fun a => φ (f (x a)))
    simpa only [hf] using h
  have eq : {y | wins (x y)} = {y | ρ ((f ∘ x) y) ≠ 0} := by
    ext y
    simp only [Set.mem_ofPred_eq,Function.comp_apply,hρ]
    exact (test (x y)).symm
  rw [eq]
  exact ((W.family H).integral φ).support ρ t

theorem terminal_from_regrouped_moment (W : Catalog S L) (H : Physical S) (code : Code S U E)
    (read : Reads S (W.place s) (W.sectors s) U E x)
    (avail : Available S U E (Physical.matrices Q).dual (Physical.matrices Q) M)
    {m : ℕ} (hm : 0 < m) {wins : I → Prop}
    (moments : ∀ i, ∃ z : O, φ z = gate m (regroupMap (M i)) ∧ ρ z = gate m (regroupMap (T i)))
    (test : ∀ i, gate m (regroupMap (T i)) ≠ 0 ↔ wins i) :
    ((W.family H).integral φ).Realizes ρ s {y | wins (x y)} :=
  terminal_from_available_moment W H code read (regroup_power_available H code avail hm) moments test

theorem terminal_of_native_moments (W : Catalog S L) (H : Physical S) (code : Code S U E)
    (read : Reads S (W.place s) (W.sectors s) U E x)
    (avail : Available S U E (Physical.matrices Q).dual (Physical.matrices Q) M)
    (moments : ∀ i m, ∃ z : O, φ z = gate m (regroupMap (M i)) ∧ ρ z = gate m (regroupMap (T i)))
    (orth : ∀ i j, i ≠ j → P i * P j = 0)
    (step : ∀ i, ∃ A p, Transition.Step (P (src i)) (P (dst i)) A (N i) p)
    (display : ∀ i, Doubled (N i) (T i)) :
    ((W.family H).integral φ).Realizes ρ s
      {y | src (x y) = dst (x y) ∧ partialTrace (N (x y)) ≠ 0} := by
  obtain ⟨m,hm,he⟩ := powered_native_terminal N T src dst P orth step display
  refine terminal_from_regrouped_moment W H code read avail hm
    (wins := fun i => src i = dst i ∧ partialTrace (N i) ≠ 0) (fun i => moments i m) ?_
  intro i
  have dec (a b : DecidableEq (X × X)) :
      @gate (X × X) K _ _ a m (regroupMap (T i)) = @gate (X × X) K _ _ b m (regroupMap (T i)) := by
    rw [Subsingleton.elim a b]
  rw [dec inferInstance (@instDecidableEqProd X X (Classical.decEq X) (Classical.decEq X))]
  exact he i

end Holant.Pauli.Route
