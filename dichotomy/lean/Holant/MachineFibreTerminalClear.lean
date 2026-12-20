import Holant.MachineFibrePureCycles
import Holant.MachineRouteNativeActualModel
import Holant.MachineBlockFibres

/-! Relate the guide's physical return to the compact pure-wire pairing.
A pure step witnesses a mate, so an all-pure cycle starts in the pure book.
Reset cycles are dealt with by the transition identities alone. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Transfer.ActualVisits
open Matrix Tour ClassicalSum.Cycle ClassicalSum.Cycle.Transition
open scoped Classical

variable {X I L : Type} [Field L] {m n b r : ℕ}
  {D : Local X I n b r L} {G : Guide n b} {x : X}
  (A : ActualVisits D G x) (P : Pairing m) (e : Fin m ↪o Fin n)

/-- A guide uses the compact pure wires for its all-pure transitions. -/
structure PureRouting where
  rule : Guide.Rule n b
  active : Station n b → Prop
  representative : G.Representative rule
  predictable : Guide.Predictable rule active
  starting : ∀ s,active (End.onWires e s,A.label (End.onWires e s))
  legal : ∀ s t,A.pure s t → rule (s,A.label s) (t,A.label t)
  inside : ∀ s t,A.pure s t → s.1 ∈ Set.range e
  next : ∀ s t,A.pure (End.onWires e s) t ↔ End.onWires e (P.advance s) = t

def returnBox (p : Tour.Path n) : Box r L :=
  Y (A.sector (p.position 0)) * (List.ofFn fun i =>
    A.transfer (p.position i) (p.position (finRotate _ i))).prod

namespace PureRouting

variable {A P e} (H : A.PureRouting P e) {K : Type} [Field K] {d : ℕ}
  (f : K →+* L) (N : End m → Matrix (Fin d) (Fin d) K) (hd : (d : L) ≠ 0)

def native : NativeActual D G x (P.extend e) (extendCoefficients e f N) :=
  A.attachPairing P e f N hd H.rule H.active H.representative H.predictable H.starting H.legal
    H.next (fun s _ => extendCoefficients e f N s) (fun s => extendCoefficients_on e f N s)
    (fun _ _ _ off pure => (off (H.inside _ _ (pure 0))).elim)

theorem trace (π : Equiv.Perm (Fin r × Fin r))
    (compare : ∀ q : Tour.Path m,q.Proper → q.Follows P → G.Permits (q.onWires e) →
      (partialTrace ((A.returnBox (q.onWires e)).submatrix π π) ≠ 0 ↔ Guide.trace N q ≠ 0)) :
    (H.native f N hd).NativeTrace π := by
  let R := H.native f N hd
  intro p hp permit
  by_cases pure : ∀ i,R.pureAt p i
  · have inside : (p.position 0).1 ∈ Set.range e := H.inside _ _ (pure 0)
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

end PureRouting
end Holant.Oracle.Transfer.ActualVisits

namespace Holant.Channel.Filtration.Data.BondLayout
open Oracle Oracle.Transfer Oracle.Tour

variable {X I L D : Type} [Field L] {s : Data D} {a b r : ℕ}
  {T : Local X I (s.formalSize a) b r L} {G : Guide (s.formalSize a) b} {x : X}
  (B : BondLayout s a) (A : ActualVisits T G x)

/-- The pure branch of the actual visit is the local bond predicate.
No condition on extraneous registered cycles is required. -/
def pureRouting
    (rule : Guide.Rule (s.formalSize a) b) (active : Station (s.formalSize a) b → Prop)
    (rep : G.Representative rule) (predict : Guide.Predictable rule active)
    (start : ∀ u : FormalEnd s a,B.IsPure u.1 → active (u,A.label u))
    (legal : ∀ u v,B.bond u (formalFlip v) → rule (u,A.label u) (v,A.label v))
    (bond : ∀ u v,A.pure u v ↔ B.bond u (formalFlip v)) :
    A.PureRouting B.layout.purePairing B.layout.pureEmbedding where
  rule := rule
  active := active
  representative := rep
  predictable := predict
  starting u := start _ ((B.layout.pureEmbedding_range _).mp (Set.mem_range_self u.1))
  legal u v h := legal u v ((bond u v).mp h)
  inside u v h := (B.layout.pureEmbedding_range _).mpr
    ((B.pure_mate u).mpr ⟨formalFlip v,(bond u v).mp h⟩)
  next u v := (bond _ _).trans (B.purePairing_match u v)

end Holant.Channel.Filtration.Data.BondLayout

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed
open Matrix Oracle Oracle.Tour ClassicalSum ClassicalSum.Cycle ClassicalSum.Cycle.Transition

variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
  {p d w : ℕ} [CharP L p] {B : Fibre K} {c : B.Valid d w Ω}
  {θ : L →ₐ[K] Ω} {hp : d < p} (F : Placed c θ hp)
  {J : Type} {b : ℕ} (names : F.A.register.Naming J d b)
  {X I : Type} {n t r : ℕ} [DecidableEq L]
  {D : Transfer.Local X I n t r L} {G : Guide n t} {x : X}

/-- It suffices to compare the physical and native returns along the
compact pure walks. This transfers directly to the generated block. -/
theorem clear_iff_pure_tests (positive : 0 < d) (e : Fin B.n ↪o Fin n)
    (A : Transfer.ActualVisits D G x) (H : A.PureRouting B.circle.pairing e)
    (π : Equiv.Perm (Fin r × Fin r))
    (compare : ∀ q : Oracle.Tour.Path B.n,q.Proper → q.Follows B.circle.pairing →
      G.Permits (q.onWires e) →
      (partialTrace ((A.returnBox (q.onWires e)).submatrix π π) ≠ 0 ↔
        Guide.trace (B.circle.pairing.pad B.w (B.circle.arc (B.matrices F.z)) d) q ≠ 0)) :
    Block.clear (some (F.block names)) ↔ ∀ i,((D.batchRegrouped G π).trial i).accepts x := by
  have hd : (d : L) ≠ 0 := fun h =>
    hp.not_ge (Nat.le_of_dvd positive ((CharP.cast_eq_zero_iff L p d).mp h))
  let N := B.circle.pairing.pad B.w (B.circle.arc (B.matrices F.z)) d
  exact F.clear_iff_embedded names e (H.native (algebraMap K L) N hd) π
    (H.trace (algebraMap K L) N hd π compare) (fun _ off active => off active.1)

end Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed
