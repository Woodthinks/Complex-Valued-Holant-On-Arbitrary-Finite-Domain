import Holant.ClassicalPacketLineTrace
import Holant.ClassicalPacketFacing
import Holant.ClassicalPinnedResidue

/-! Local packet probes do not need a choice of representatives as
physical data. Contracting the ket and its adjoint against the same
packet actions tests whether the local amplitude is nonzero. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section

namespace Holant.Many.Local
open Matrix Channel Pauli Pauli.Conditional Pauli.Display Pauli.Change Pauli.Assembly Cook.Directed
  ClassicalSum PhaseFlow.Local
open scoped Classical Kronecker
attribute [local instance] tupleSort Family.tupleEq Catalog.occupiedTuple

variable {C D W E T σ F K O : Type} {I : W → Type} [Fintype E] [DecidableEq E]
  [Fintype W] [DecidableEq W] [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  [Fintype D] [DecidableEq D]
  (pin : (Σ v,I v) ≃ E × Bool) (f : ∀ v,(I v → D) → ℂ)

def packetLocalTrace (B : T → E → Channel.Op (D × D)) (ts : List T) (v : W) :=
  packetTrace (doublePin (I v)) (adjointCopy (f v))
    (fun t i => faceMatrix (pin ⟨v,i⟩).2 (B t (pin ⟨v,i⟩).1)) ts

omit [DecidableEq D] in
omit [Fintype W] [DecidableEq W] in
theorem double_expectation_star (v : W) (A : I v → Channel.Op D) :
    packetExpectation (doublePin (I v)) (adjointCopy (f v)) A true =
      star (packetExpectation (doublePin (I v)) (adjointCopy (f v)) A false) := by
  change (∑ x : I v → D,∑ y : I v → D,star (star (f v x)) * star (f v y) *
    ∏ i,star (A i (x i) (y i))) =
    star (∑ x : I v → D,∑ y : I v → D,star (f v x) * f v y * ∏ i,A i (x i) (y i))
  simp only [star_sum,star_mul',star_prod]

omit [DecidableEq D] in
omit [Fintype E] [DecidableEq E] [Fintype W] [DecidableEq W] in
theorem double_expectation_first (v : W) (M : E → Channel.Op D) :
    packetExpectation (doublePin (I v)) (adjointCopy (f v))
      (fun i => faceAction (pin ⟨v,i⟩).2 (M (pin ⟨v,i⟩).1)) false =
      packetExpectation pin f M v := by
  unfold packetExpectation
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  refine congrArg (_ * ·) (Finset.prod_congr rfl ?_)
  intro i _
  change faceAction (pin ⟨v,i⟩).2 (M (pin ⟨v,i⟩).1) (x i) (y i) = _
  cases (pin ⟨v,i⟩).2 <;> rfl

theorem faceAction_prod (b : Bool) (ts : List T) (A : T → Channel.Op D) :
    (ts.map fun t => faceAction b (A t)).prod = faceAction b (ts.map A).prod := by
  cases b with
  | false => rfl
  | true =>
    change (ts.map fun t => (A t).map (starRingEnd ℂ)).prod = (ts.map A).prod.map (starRingEnd ℂ)
    induction ts with
    | nil => simp
    | cons t ts ih => rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,ih,Matrix.map_mul]

omit [Fintype E] [DecidableEq E] [Fintype W] [DecidableEq W] in
theorem packetLocalTrace_ne (B : T → E → Channel.Op (D × D)) (ts : List T) (v : W)
    (M : T → E → Channel.Op D) (w : T → E → ℂ)
    (form : ∀ t e,B t e = w t e • Channel.outer (M t e)) (live : ∀ t e,w t e ≠ 0) :
    packetLocalTrace pin f B ts v ≠ 0 ↔
      packetExpectation pin f (fun e => (ts.map fun t => M t e).prod) v ≠ 0 := by
  let A (t : T) (i : I v) := faceAction (pin ⟨v,i⟩).2 (M t (pin ⟨v,i⟩).1)
  let c (t : T) (i : I v) := w t (pin ⟨v,i⟩).1
  have nonzero : (ts.map fun t => ∏ i,c t i).prod ≠ 0 := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      rw [List.map_cons,List.prod_cons]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => live t _) ih
  have eq : (fun i => (ts.map fun t => A t i).prod) =
      (fun i => faceAction (pin ⟨v,i⟩).2 (ts.map fun t => M t (pin ⟨v,i⟩).1).prod) :=
    funext fun i => faceAction_prod _ _ _
  unfold packetLocalTrace
  rw [packetTrace_formula _ _ _ ts A c (fun t i => by rw [form,faceMatrix_outer]),eq,
    Fintype.prod_bool,double_expectation_star,double_expectation_first pin f v (fun e => (ts.map fun t => M t e).prod)]
  simp [nonzero]

variable [Fintype C] [DecidableEq C] [Nonempty D] [Fintype F] [DecidableEq F]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} {L : σ → Type} [∀ u,Fintype (L u)]
  (P : E → Placement C D D) (Q : ∀ v,I v → Placement C D D)
  (H : Pauli.Physical S) (tied : Tied pin P Q) (available : ∀ v,Available (Q v) S (f v))
  (A : Catalog S L) (s : F → σ)

include tied available in
omit [Fintype E] [DecidableEq E] [Fintype W] [DecidableEq W] in
theorem packetLocalTrace_has
    {Z : T → E → Type} [∀ t e,Fintype (Z t e)]
    (B : ∀ t e,Z t e → Channel.Op (D × D))
    (code : ∀ t e,Code S (Pauli.Physical.matrices (P e)) (B t e))
    (choice : Tuple L s → ∀ t e,Z t e)
    (read : ∀ t e,Reads S (A.place s) (A.sectors s)
      (Pauli.Physical.matrices (P e)) (B t e) (fun x => choice x t e))
    (ts : List T) (v : W) :
    (A.family H).has s (fun x => packetLocalTrace pin f (fun t e => B t e (choice x t e)) ts v) := by
  have both (b : Bool) : Available (fun i => if b then (Q v i).dual else Q v i)
      S (adjointCopy (f v) b) := by
    cases b with
    | false => exact available v
    | true => exact Available.adjoint_tensor (Q v) (available v)
  have density := wireDensity_available (doublePin (I v)) (Q v) _ _ H (double_tied (Q v)) both
  exact A.packet_product_trace (Q v) s H
    (Z := fun t i => Z t (pin ⟨v,i⟩).1)
    (fun t i => faceMatrix (pin ⟨v,i⟩).2 ∘ B t (pin ⟨v,i⟩).1)
    (fun t i => (tied ⟨v,i⟩).code (code t _))
    (fun x t i => choice x t (pin ⟨v,i⟩).1)
    (fun t i => (tied ⟨v,i⟩).read (read t _))
    (wireDensity (doublePin (I v)) (adjointCopy (f v))) density ts

end Holant.Many.Local
