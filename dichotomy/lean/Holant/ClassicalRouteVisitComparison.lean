import Holant.ClassicalRouteSpinComparison
import Holant.ClassicalRouteTransferLift
import Holant.MachineRouteTerminalTables
import Holant.MachineRouteJointSlotVisits
import Holant.ClassicalRouteSlotReduction
import Holant.MachineRouteVisitCases

/-! Compare a numerical visit with its physical transfer using paired
integral forward and backward matrices. Reset visits use the two
actual sector projectors and the target's invertible trace. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli.Route.Comparison
open Matrix ClassicalSum.Cycle ClassicalSum.Cycle.Transition Oracle.Chart.Transfer
open scoped Classical

variable {D K L : Type} [Fintype D] [DecidableEq D] [Field K] [Field L]
  {ν : Descent.Place L} {j : K →+* L} {d : ℕ} (e : Fin d ≃ D × D)
  (a b : SpinFrame D L)

local notation "A" => numberedGauge e (Prod.fst a)
local notation "B" => numberedGauge e (Prod.fst b)
local notation "U" => numberedGauge e (Prod.snd a)
local notation "V" => numberedGauge e (Prod.snd b)

/-- The converse of `Comparison.along_ofSpinFrames`. Both comparisons
act on their corresponding raw transfer, in the forward direction. -/
theorem of_along_reindexed
    {M : Map (Fin d) (Fin d)} {R : Oracle.Transfer.Box d K}
    {T : MapOn (D × D) L}
    (physical : Along ν (a.1.matrixLift.reframe b.1.matrixLift (unnumberTransfer e M)) T)
    (numeric : T = a.2.matrixLift.reframe b.2.matrixLift ((unnumberTransfer e R).map j)) :
    (Comparison.ofSpinFrames e ν.A.subtype ν.reduce j Subtype.val_injective).reads a b M R := by
  obtain ⟨F,hF,hR⟩ := physical
  refine ⟨F.submatrix (e.prodCongr e) (e.prodCongr e),?_,?_⟩
  · change (F.map ν.A.subtype).submatrix (e.prodCongr e) (e.prodCongr e) = _
    rw [hF,a.1.matrixLift.reframe_reindex b.1.matrixLift e,number_unnumber]
    rfl
  · change (F.map ν.reduce).submatrix (e.prodCongr e) (e.prodCongr e) = _
    rw [hR,numeric,a.2.matrixLift.reframe_reindex b.2.matrixLift e]
    change (U).reframe V ((unnumberTransfer e (R.map j)).submatrix
      (e.prodCongr e) (e.prodCongr e)) = _
    rw [number_unnumber]

/-- If the numerical transfer is already reframed from the reduction,
the comparison uses the inverse numerical frames. -/
theorem of_along_reindexed_inverse
    {M : Map (Fin d) (Fin d)} {R : Oracle.Transfer.Box d K}
    {T : MapOn (D × D) L}
    (physical : Along ν (a.1.matrixLift.reframe b.1.matrixLift (unnumberTransfer e M)) T)
    (numeric : (unnumberTransfer e R).map j = a.2.matrixLift.reframe b.2.matrixLift T) :
    InFrames ν.A.subtype ν.reduce j (A,(U).inverseFrame) (B,(V).inverseFrame) M R := by
  apply InFrames.of_reduction (T := T.submatrix (e.prodCongr e) (e.prodCongr e))
  · obtain ⟨F,hF,hR⟩ := physical
    refine ⟨F.submatrix (e.prodCongr e) (e.prodCongr e),?_,?_⟩
    · change (F.map ν.A.subtype).submatrix (e.prodCongr e) (e.prodCongr e) = _
      rw [hF,a.1.matrixLift.reframe_reindex b.1.matrixLift e,number_unnumber]
      rfl
    · exact congrArg (fun Q : MapOn (D × D) L => Q.submatrix (e.prodCongr e) (e.prodCongr e)) hR
  · have h := congrArg (fun Q : MapOn (D × D) L => Q.submatrix (e.prodCongr e) (e.prodCongr e)) numeric
    change (unnumberTransfer e (R.map j)).submatrix (e.prodCongr e) (e.prodCongr e) =
      (a.2.matrixLift.reframe b.2.matrixLift T).submatrix (e.prodCongr e) (e.prodCongr e) at h
    rw [number_unnumber,a.2.matrixLift.reframe_reindex b.2.matrixLift e] at h
    exact h

theorem pure_visit {M N : Matrix (Fin d) (Fin d) ℂ} {M' N' : Matrix (Fin d) (Fin d) K}
    (forward : Along ν ((A).U * M * (B).V) ((U).U * M'.map j * (V).V))
    (backward : Along ν ((B).U * N * (A).V) ((V).U * N'.map j * (U).V)) :
    (Comparison.ofSpinFrames e ν.A.subtype ν.reduce j Subtype.val_injective).reads a b
      (C M N) (C M' N') := by
  have transfer := forward.transfer_conjugation backward
  rw [Matrix.mul_assoc (B).U N (A).V,← (A).reframe_conjugation B M N] at transfer
  have numeric : (U).reframe V ((C M' N').map j) =
      C ((U).U * M'.map j * (V).V) ((V).U * N'.map j * (U).V) := by
    have mapped : (C M' N').map j = C (M'.map j) (N'.map j) := by
      ext x y
      simp only [C,ClassicalSum.Cycle.conjugation,Matrix.of_apply,Matrix.map_apply,map_mul]
    rw [mapped,(U).reframe_conjugation]
    simp only [Matrix.mul_assoc]
  obtain ⟨T,hT,hR⟩ := transfer
  exact ⟨T,hT,hR.trans numeric.symm⟩

theorem reset_visit {P Q : Matrix (Fin d) (Fin d) ℂ} {P' Q' : Matrix (Fin d) (Fin d) K}
    (start : Along ν ((A).U * P * (A).V) ((U).U * P'.map j * (U).V))
    (finish : Along ν ((B).U * Q * (B).V) ((V).U * Q'.map j * (V).V))
    (live : ((V).U * Q'.map j * (V).V).trace ≠ 0) :
    (Comparison.ofSpinFrames e ν.A.subtype ν.reduce j Subtype.val_injective).reads a b
      (Z P Q) (Z P' Q') := by
  have transfer := start.transfer_reset finish live
  rw [← (A).reframe_reset B P Q] at transfer
  have mapped : (Z P' Q').map j = Z (P'.map j) (Q'.map j) := by
    ext x y
    simp only [Z,Matrix.of_apply,Matrix.map_apply,map_mul,Matrix.trace,Matrix.diag_apply,map_sum,
      map_inv₀]
  have numeric : (U).reframe V ((Z P' Q').map j) =
      Z ((U).U * P'.map j * (U).V) ((V).U * Q'.map j * (V).V) := by
    rw [mapped,(U).reframe_reset]
  obtain ⟨T,hT,hR⟩ := transfer
  exact ⟨T,hT,hR.trans numeric.symm⟩

end Holant.Pauli.Route.Comparison

namespace Holant.Oracle.Chart.Transfer.Along
open Matrix ClassicalSum.Cycle ClassicalSum.Cycle.Transition Oracle.Transfer
open scoped Classical

variable {X A B K : Type} [Fintype X] [Fintype A] [Fintype B] [Field K]
  {ν : Descent.Place K} {P Q : Matrix X X ℂ} {P' Q' : Matrix X X K}
  {s : SlotLift P A} {t : SlotLift Q B} {s' : SlotLift P' A} {t' : SlotLift Q' B}

/-- A pair of integral slot frames turns the same primal coefficient
and its reciprocal into the two numerical route bridges. -/
theorem slot_bridge {M : Matrix A B ℂ} {N : Matrix B A ℂ}
    {M' : Matrix A B K} {N' : Matrix B A K}
    (left : Along ν s.U s'.U) (right : Along ν t.V t'.V)
    (forward : Along ν M M') (backward : Along ν N N') :
    Along ν (s.bridge t M N) (s'.bridge t' M' N') :=
  (left.mul (forward.between_pair backward)).mul right

theorem slot_bridge_pair {M : Matrix A B ℂ} {N : Matrix B A ℂ}
    {M' : Matrix A B K} {N' : Matrix B A K}
    (sourceU : Along ν s.U s'.U) (sourceV : Along ν s.V s'.V)
    (targetU : Along ν t.U t'.U) (targetV : Along ν t.V t'.V)
    (forward : Along ν M M') (backward : Along ν N N') :
    Along ν (C (s.bridge t M N) (t.bridge s N M))
      (C (s'.bridge t' M' N') (t'.bridge s' N' M')) :=
  (sourceU.slot_bridge targetV forward backward).transfer_conjugation
    (targetU.slot_bridge sourceV backward forward)

end Holant.Oracle.Chart.Transfer.Along

namespace Holant.Pauli.Route
open Matrix ClassicalSum.Cycle ClassicalSum.Cycle.Transition Oracle.Chart.Transfer Oracle.Transfer
open scoped Classical

variable {D K L : Type} [Fintype D] [DecidableEq D] [Field K] [Field L]
  {ν : Descent.Place L} {j : K →+* L} {b d : ℕ} [NeZero d]
  (e : Fin d ≃ D × D) (a c : SpinFrame D L)

local notation "A" => numberedGauge e (Prod.fst a)
local notation "B" => numberedGauge e (Prod.fst c)
local notation "U" => numberedGauge e (Prod.snd a)
local notation "V" => numberedGauge e (Prod.snd c)
local notation "read" => Comparison.reads (Comparison.ofSpinFrames e ν.A.subtype ν.reduce j Subtype.val_injective) a c

omit [NeZero d] in
/-- One tested input visit and its complex physical visit use the
same branch, endpoint names and paired integral matrices. -/
theorem actualVisit_rel (active pure : Bool) (i k : Fin b)
    (P Q M N : Matrix (Fin d) (Fin d) ℂ) (P' Q' M' N' : Matrix (Fin d) (Fin d) K)
    (start : pure = false → Along ν ((A).U * P * (A).V) ((U).U * P'.map j * (U).V))
    (finish : pure = false → Along ν ((B).U * Q * (B).V) ((V).U * Q'.map j * (V).V))
    (trace : pure = false → ((V).U * Q'.map j * (V).V).trace ≠ 0)
    (forward : pure = true → Along ν ((A).U * M * (B).V) ((U).U * M'.map j * (V).V))
    (backward : pure = true → Along ν ((B).U * N * (A).V) ((V).U * N'.map j * (U).V)) :
    Option.Rel (Transferred read) (routeVisitKey active pure i k P Q M N)
      (routeVisitKey active pure i k P' Q' M' N') := by
  cases active with
  | false => exact Option.Rel.none
  | true =>
    cases pure with
    | false =>
      change Option.Rel _ (some (i,k,Z P Q)) (some (i,k,Z P' Q'))
      exact Option.Rel.some ⟨rfl,rfl,Comparison.reset_visit e a c (start rfl) (finish rfl) (trace rfl)⟩
    | true =>
      change Option.Rel _ (some (i,k,C M N)) (some (i,k,C M' N'))
      exact Option.Rel.some ⟨rfl,rfl,Comparison.pure_visit e a c (forward rfl) (backward rfl)⟩

omit [NeZero d] in
/-- The compiled query and its physical visit remain related after the
machine has selected its primal column and reciprocal. -/
theorem compiledVisit_rel
    {X : Type} {K₀ : X → Type} [∀ x,Field (K₀ x)]
    {active pure : X → Prop} [∀ x,Decidable (active x)] [∀ x,Decidable (pure x)]
    {source target : X → Fin b}
    {P Q M N : X → Matrix (Fin d) (Fin d) ℂ}
    {P' Q' : ∀ x,Matrix (Fin d) (Fin d) (K₀ x)}
    {ι : ∀ x,K₀ x →+* L}
    (m n : ∀ y : Oracle.Transfer.PureCase (active := active) (pure := pure),
      Matrix (Fin d) (Fin d) (K₀ y.val))
    (selected : ∀ y : Oracle.Transfer.PureCase (active := active) (pure := pure),
      Key b d (K₀ y.val))
    (key : ∀ y,selected y = (source y.val,target y.val,C (m y) (n y)))
    (start : ∀ x,active x → ¬pure x → Along ν ((A).U * P x * (A).V)
      ((U).U * (P' x).map (ι x) * (U).V))
    (finish : ∀ x,active x → ¬pure x → Along ν ((B).U * Q x * (B).V)
      ((V).U * (Q' x).map (ι x) * (V).V))
    (trace : ∀ x,active x → ¬pure x → ((V).U * (Q' x).map (ι x) * (V).V).trace ≠ 0)
    (forward : ∀ y,Along ν ((A).U * M y.val * (B).V) ((U).U * (m y).map (ι y.val) * (V).V))
    (backward : ∀ y,Along ν ((B).U * N y.val * (A).V) ((V).U * (n y).map (ι y.val) * (U).V))
    (x : X) :
    Option.Rel (Transferred ((Comparison.ofSpinFrames e ν.A.subtype ν.reduce (ι x) Subtype.val_injective).reads a c))
      (routeVisitKey (decide (active x)) (decide (pure x)) (source x) (target x)
        (P x) (Q x) (M x) (N x))
      (compiledVisit (active := active) (pure := pure) (source := source) (target := target)
        (P := P') (Q := Q') selected x) := by
  by_cases ha : active x
  · by_cases hp : pure x
    · let y : Oracle.Transfer.PureCase (active := active) (pure := pure) := ⟨x,ha,hp⟩
      rw [compiledVisit,dite_eq_left (show active x ∧ pure x from ⟨ha,hp⟩)]
      change Option.Rel _ _ (some (selected y))
      rw [key y,decide_eq_true ha,decide_eq_true hp]
      exact Option.Rel.some ⟨rfl,rfl,Comparison.pure_visit e a c (forward y) (backward y)⟩
    · rw [compiledVisit,dite_eq_right (show ¬(active x ∧ pure x) from fun h => hp h.2),
        ite_eq_left ha,decide_eq_true ha,decide_eq_false hp]
      exact Option.Rel.some ⟨rfl,rfl,Comparison.reset_visit e a c (start x ha hp)
        (finish x ha hp) (trace x ha hp)⟩
  · simp [routeVisitKey,compiledVisit,ha]

end Holant.Pauli.Route
