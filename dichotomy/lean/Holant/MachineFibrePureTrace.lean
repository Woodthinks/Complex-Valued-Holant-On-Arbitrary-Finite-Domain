import Holant.MachineFibreTerminalClear
import Holant.MachineFibreSlotTrace
import Holant.MachineTerminalFrames

/-! Assemble a physical pure-cycle test from individual matrix identities.
Adjacent endpoint alphabets can differ. Their two-sided inverses identify
the cardinalities, allowing a single alphabet on each closed walk. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Transfer.ActualVisits
open Matrix Tour ClassicalSum.Cycle ClassicalSum.Cycle.Transition
  Oracle.Chart.Transfer Pauli.Route
open scoped Classical

variable {X I L Ω D : Type} [Field L] [Field Ω] [Fintype D]
  {m n t r d : ℕ} {T : Local X I n t r L} {G : Guide n t} {x : X}
  (A : ActualVisits T G x) (P : Pairing m) (e : Fin m ↪o Fin n)
  (num : Fin r ≃ D × D) (j : L →+* Ω)

def slotProjector (s : End m) : Matrix (D × D) (D × D) Ω :=
  ((A.sector (End.onWires e s)).submatrix num.symm num.symm).map j

def slotTransfer (s u : End m) :=
  (unnumberTransfer num (A.transfer (End.onWires e s) (End.onWires e u))).map j

/-- Only the actual pure ends require charts. The coefficient identity
allows a nonzero scalar on each local transition. -/
structure PureSlots (entries : End m → Matrix (Fin d) (Fin d) Ω) where
  letters : End m → Type
  [finite : ∀ s,Fintype (letters s)]
  lift : ∀ s,SlotLift (A.slotProjector e num j s) (letters s)
  trace : ∀ s,(lift s).TraceLaw
  embed : ∀ s,Matrix (Fin d) (letters s) Ω
  read : ∀ s,Matrix (letters s) (Fin d) Ω
  retract : ∀ s,read s * embed s = 1
  step : ∀ s u,P.advance s = u →
    ∃ (M : Matrix (letters s) (letters u) Ω) (N : Matrix (letters u) (letters s) Ω),
      M * N = 1 ∧ N * M = 1 ∧
      A.slotTransfer e num j s u =
        C ((lift s).bridge (lift u) M N) ((lift u).bridge (lift s) N M) ∧
      ∃ c : Ω,c ≠ 0 ∧ entries s = c • (embed s * M * read u)

namespace PureSlots
variable {A P e num j} {entries : End m → Matrix (Fin d) (Fin d) Ω}
  (S : A.PureSlots P e num j entries)

include S in
/-- Lift each step to the alphabet at the first cut. The same change of
letters is used on the physical boxes and on the native coefficients. -/
theorem cycle (q : Tour.Path m) (follows : q.Follows P) :
    let transfer := List.ofFn fun k =>
      A.slotTransfer e num j (q.position k) (q.position (finRotate _ k))
    partialTrace (regroupMap (Y (A.slotProjector e num j (q.position 0)) * transfer.prod)) ≠ 0 ↔
      Guide.trace entries q ≠ 0 := by
  let _ := S.finite
  choose M N mn nm visit coeff using fun k => S.step _ _ (follows k)
  let pos := q.position
  have size (i : Fin (q.steps+1)) : Fintype.card (S.letters (pos 0)) =
      Fintype.card (S.letters (pos i)) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have eq := Oracle.Chart.rank_of_paired_frame (mn i.castSucc) (nm i.castSucc)
      have turn : finRotate _ i.castSucc = i.succ := finRotate_of_lt i.isLt
      rw [Matrix.rank_one,turn] at eq
      exact ih.trans eq
  let B := S.letters (pos 0)
  let ren (i : Fin (q.steps+1)) : B ≃ S.letters (pos i) := Fintype.equivOfCardEq (size i)
  let next := finRotate (q.steps+1)
  let project (i : Fin (q.steps+1)) := A.slotProjector e num j (pos i)
  let frame (i : Fin (q.steps+1)) : SlotLift (project i) B := (S.lift (pos i)).retype (ren i)
  let F (i : Fin (q.steps+1)) := (M i).submatrix (ren i) (ren (next i))
  let R (i : Fin (q.steps+1)) := (N i).submatrix (ren (next i)) (ren i)
  let U (i : Fin (q.steps+1)) := (S.embed (pos i)).submatrix id (ren i)
  let V (i : Fin (q.steps+1)) := (S.read (pos i)).submatrix (ren i) id
  have forward (i : Fin (q.steps+1)) : F i * R i = 1 := by
    unfold F R
    rw [Matrix.submatrix_mul_equiv,mn,Matrix.submatrix_one_equiv]
  have reverse (i : Fin (q.steps+1)) : R i * F i = 1 := by
    unfold F R
    rw [Matrix.submatrix_mul_equiv,nm,Matrix.submatrix_one_equiv]
  have boxes (i : Fin (q.steps+1)) :
      A.slotTransfer e num j (pos i) (pos (next i)) =
        C ((frame i).bridge (frame (next i)) (F i) (R i))
          ((frame (next i)).bridge (frame i) (R i) (F i)) := by
    unfold frame F R
    rw [SlotLift.retype_bridge,SlotLift.retype_bridge]
    exact visit i
  have left (i : Fin (q.steps+1)) : V i * U i * F i = F i := by
    unfold U V
    rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,S.retract,
      Matrix.submatrix_one_equiv,Matrix.one_mul]
  have projective (i : Fin (q.steps+1)) :
      ∃ c : Ω,c ≠ 0 ∧ entries (pos i) = c • (U i * F i * V (next i)) := by
    unfold U F V
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]
    exact coeff i
  have native := projective_framed_cycle_nonzero F U V (entries ∘ pos) left projective
  have physical := SlotLift.trace_of_cycle project frame ((S.trace _).retype (ren 0)) F R forward reverse
  change partialTrace (regroupMap (Y (project 0) * (List.ofFn fun i =>
    A.slotTransfer e num j (pos i) (pos (next i))).prod)) ≠ 0 ↔ _
  rw [funext boxes]
  exact physical.trans native.symm

variable {K : Type} [Field K] (f : K →+* L) (N : End m → Matrix (Fin d) (Fin d) K)

/-- The comparison passes through the two coefficient embeddings. -/
theorem compare
    (H : A.PureRouting P e) (hd : (d : L) ≠ 0)
    (S : A.PureSlots P e num j (fun s => (N s).map (j.comp f)))
    (q : Tour.Path m) (follows : q.Follows P) :
    partialTrace ((A.returnBox (q.onWires e)).submatrix (numberedRegroup num) (numberedRegroup num)) ≠ 0 ↔
      Guide.trace N q ≠ 0 := by
  let R := H.native f N hd
  have read := (R.return_test_overfield num j (q.onWires e)).symm
  rw [R.mapped_return] at read
  have native := S.cycle q follows
  have mapTrace : Guide.trace (fun s => (N s).map (j.comp f)) q = (j.comp f) (Guide.trace N q) := by
    let walk : Walk K := ⟨d,q.steps,N ∘ q.position⟩
    change (walk.change (j.comp f)).value = (j.comp f) walk.value
    rw [Walk.value_correct,Walk.change_contraction,← Walk.value_correct]
  dsimp only at native
  rw [mapTrace,map_ne_zero_iff _ (j.comp f).injective] at native
  exact read.trans native

end PureSlots
end Holant.Oracle.Transfer.ActualVisits

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed
open Matrix Oracle Oracle.Tour ClassicalSum ClassicalSum.Cycle Oracle.Chart.Transfer Pauli.Route

variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
  {p d w : ℕ} [CharP L p] {B : Fibre K} {c : B.Valid d w Ω}
  {θ : L →ₐ[K] Ω} {hp : d < p} (F : Placed c θ hp)
  {J : Type} {b : ℕ} (names : F.A.register.Naming J d b)
  {X I D : Type} [Fintype D] {n t r : ℕ} [DecidableEq L]
  {T : Transfer.Local X I n t r L} {G : Guide n t} {x : X}

theorem clear_iff_pure_slots (positive : 0 < d) (e : Fin B.n ↪o Fin n)
    (A : Transfer.ActualVisits T G x) (H : A.PureRouting B.circle.pairing e)
    (num : Fin r ≃ D × D)
    (S : A.PureSlots B.circle.pairing e num θ.toRingHom (fun s =>
      (B.circle.pairing.pad B.w (B.circle.arc (B.matrices F.z)) d s).map (algebraMap K Ω))) :
    Block.clear (some (F.block names)) ↔
      ∀ i,((T.batchRegrouped G (numberedRegroup num)).trial i).accepts x := by
  have hd : (d : L) ≠ 0 := fun h =>
    hp.not_ge (Nat.le_of_dvd positive ((CharP.cast_eq_zero_iff L p d).mp h))
  apply F.clear_iff_pure_tests names positive e A H
  intro q _ follows _
  have changeField : θ.toRingHom.comp (algebraMap K L) = algebraMap K Ω := by
    ext a
    exact θ.commutes a
  refine Transfer.ActualVisits.PureSlots.compare (num:=num) (j:=θ.toRingHom) (algebraMap K L)
    (B.circle.pairing.pad B.w (B.circle.arc (B.matrices F.z)) d) H hd ?_ q follows
  rw [changeField]
  exact S

end Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed
