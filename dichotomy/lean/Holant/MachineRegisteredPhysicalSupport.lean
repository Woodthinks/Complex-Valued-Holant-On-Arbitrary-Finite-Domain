import Holant.MachineRegisteredConditions
import Holant.ScalarLocalLineSupport
import Holant.ClassicalUnitNormalize

/-! Convert physical zero-one line probes into the registered constraints
used by the scalar sweep. The physical probe may use squared amplitudes,
while the numerical constraint reads the actual field coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Routing.Panel
open ClassicalSum Pauli Pauli.Display Cook.Directed Matrix Channel Pauli.Assembly
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq

variable {w n : ℕ} (P : Panel w) {K O : Type} [Field K] [DecidableEq K] [CommRing O]
  (base : P.row) (scope : Fin n → List P.S.I) (value : Fin n → P.row → K)
  (family : ClassicalSum.Family P.D) (φ : O →+* ℂ) (ρ : O →+* K)

theorem registeredConditions_valid_of_realizes
    (depends : ∀ i (x y : P.row), (∀ j ∈ scope i,x j = y j) → value i x = value i y)
    (probe : Fin n → Set P.row)
    (agree : ∀ i x,x ∈ probe i ↔ value i x ≠ 0)
    (physical : ∀ i,(family.integral φ).Realizes ρ
      (Layout.sorts P.U.sort P.V.sort P.W.sort) (probe i)) :
    ∀ i,family.Valid φ ρ (Layout.sorts P.U.sort P.V.sort P.W.sort)
      (P.registeredConditions base scope value i) := by
  intro i
  refine ⟨Constraint.bounded_sound P.S.L base ?_,?_⟩
  · intro x y h
    exact congrArg (fun t : K => decide (t ≠ 0)) (depends i x y h)
  · have relation : (P.registeredConditions base scope value i).rel = probe i := by
      ext x
      change decide (value i x ≠ 0) = true ↔ x ∈ probe i
      exact decide_eq_true_iff.trans (agree i x).symm
    change (family.integral φ).Realizes ρ (Layout.sorts P.U.sort P.V.sort P.W.sort)
      (P.registeredConditions base scope value i).rel
    rw [relation]
    exact physical i

end Holant.Oracle.Routing.Panel

namespace Holant.Pauli.Display
open Matrix Channel Cook.Directed Pauli.Conditional Pauli.Assembly Pauli.Change ClassicalSum
open scoped Classical Kronecker
attribute [local instance] tupleSort Family.tupleEq Catalog.occupiedTuple

variable {C D X I σ F : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  {G : Bundle C} {S : Set (Gate G D)} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
  {L : σ → Type} [∀ s,Fintype (L s)] {J : I → Type} [∀ i,Fintype (J i)]
  {B : I → Type} [∀ i,Fintype (B i)] [∀ i,DecidableEq (B i)] [∀ i,Nonempty (B i)]
  {O K : Type} [CommRing O] [Field K]
  (Q : ∀ i,Placement C D (B i)) (f : Config B → ℂ)
  (M : ∀ i,J i → Op (B i)) (weights : ∀ i,J i → ℂ)
  (H : Pauli.Physical S) (A : Catalog S L) {s : F → σ} (j : Tuple L s → ∀ i,J i)
  (φ : O →+* ℂ) (ρ : O →+* K) (value : Tuple L s → K)

theorem numerical_line_support
    (available : Available Q S f)
    (lines : ∀ i,Code S (Pauli.Physical.matrices (Q i)) (fun a => weights i a • Channel.outer (M i a)))
    (reads : Reads S (A.place s) (A.sectors s) (arena (fun i => Pauli.Physical.matrices (Q i)))
      (family (fun i a => weights i a • Channel.outer (M i a))) j)
    (agree : ∀ x,value x ≠ 0 ↔ lineLocal f M (j x) ≠ 0) :
    ((A.family H).integral φ).Realizes ρ s {x | value x ≠ 0} :=
  lineLocal_realizes Q f M weights H A j available lines reads φ ρ agree

end Holant.Pauli.Display

namespace Holant.ClassicalSum.Family
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq

variable {σ I K : Type} {D : σ → Type} [∀ t,Fintype (D t)] [Fintype I]
  [Field K] {s : I → σ} (C : Family D) (ν : Descent.Place K)

/-- Consume the weighted physical line observable and remove its
unit normalization in the same integral classical family. -/
theorem residue_of_weighted_lines
    (numerator denominator : Tuple D s → ν.A) (line : Tuple D s → K)
    (weighted : C.has s (ν.A.subtype ∘ numerator))
    (weights : C.has s (ν.A.subtype ∘ denominator))
    (unit : ∀ x,ν.reduce (denominator x) = 0 → denominator x = 0)
    (eq : ∀ x,line x = ν.reduce (numerator x) / ν.reduce (denominator x)) :
    C.residue ν.A.subtype ν.reduce s line := by
  have h := C.residue_div_units ν weighted weights unit
  exact (funext eq).symm ▸ h

end Holant.ClassicalSum.Family

namespace Holant.Many.Local
open Matrix Channel Pauli Pauli.Conditional Pauli.Display Pauli.Change Pauli.Assembly Cook.Directed
  ClassicalSum
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq Catalog.occupiedTuple

variable {C D W E σ F K : Type} {I : W → Type} [Fintype E] [DecidableEq E]
  [Fintype W] [DecidableEq W] [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype F] [DecidableEq F] {L : σ → Type} [∀ a,Fintype (L a)] [Field K]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  (pin : (Σ v,I v) ≃ E × Bool) (P : E → Placement C D D) (Q : ∀ v,I v → Placement C D D)
  (f : ∀ v,(I v → D) → ℂ) {J : E → Type} [∀ e,Fintype (J e)] [∀ e,DecidableEq (J e)]
  (H : Pauli.Physical S) (tied : Tied pin P Q) (available : ∀ v,Available (Q v) S (f v))
  (M : ∀ e,J e → Channel.Op D) (weight : ∀ e,J e → ℂ)
  (line : ∀ e,Code S (Pauli.Physical.matrices (P e)) (fun j => weight e j • Channel.outer (M e j)))
  (A : Catalog S L) {s : F → σ} (choice : Tuple L s → ∀ e,J e)
  (reads : Reads S (A.place s) (A.sectors s) (arena (fun e => Pauli.Physical.matrices (P e)))
    (family (fun e j => weight e j • Channel.outer (M e j))) choice)
  (ν : Descent.Place K)

include tied available line reads in
omit [(e : E) → DecidableEq (J e)] in
/-- The physical weighted line observable supplies the numerator of the
actual residue line value in the same terminal catalogue. -/
theorem lineProduct_residue
    (numerator denominator : Tuple L s → ν.A) (value : Tuple L s → K)
    (numeratorRead : ∀ x,ν.A.subtype (numerator x) =
      (∏ e,weight e (choice x e)) * lineProduct pin f M (choice x))
    (denominatorRead : (A.family H).has s (ν.A.subtype ∘ denominator))
    (unit : ∀ x,ν.reduce (denominator x) = 0 → denominator x = 0)
    (valueRead : ∀ x,value x = ν.reduce (numerator x) / ν.reduce (denominator x)) :
    (A.family H).residue ν.A.subtype ν.reduce s value := by
  have weighted : (A.family H).has s (ν.A.subtype ∘ numerator) := by
    have h := lineProduct_weighted_has pin P Q f H tied available M weight line A choice reads
    have eq : ν.A.subtype ∘ numerator = fun x =>
        (∏ e,weight e (choice x e)) * lineProduct pin f M (choice x) := funext numeratorRead
    rw [eq]
    exact h
  exact ClassicalSum.Family.residue_of_weighted_lines (A.family H) ν numerator denominator value
    weighted denominatorRead unit valueRead

end Holant.Many.Local
