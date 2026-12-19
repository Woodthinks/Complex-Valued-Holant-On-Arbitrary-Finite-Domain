import Holant.ScalarCoverRegisteredGuide
import Holant.ScalarCoverRegisteredEntry
import Holant.ScalarCoverRegisteredVisit

/-! A registered route uses the same normalized residue line as the
retained row slice, regardless of which live primal entry was decoded. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section

namespace Holant.Channel.Filtration.Link

open Matrix Oracle.Chart.Transfer

variable {K X Y : Type} [Field K] {ν : Descent.Place K}
  {A : Matrix X Y ℂ} {B C : Matrix X Y K}

theorem Reads.projective_of_same_source (left : Channel.Filtration.Link.Reads ν.A.subtype ν.reduce A B)
    (right : Channel.Filtration.Link.Reads ν.A.subtype ν.reduce A C) (live : B ≠ 0) (refLive : C ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ B = c • C := by
  obtain ⟨M,c,hM,rfl⟩ := right
  exact left.projective_of_lift ⟨M,hM,rfl⟩ ⟨c,rfl⟩ live refLive

end Holant.Channel.Filtration.Link

namespace Holant.Oracle.Transfer.RegisteredCycle

open Matrix
open scoped Classical

variable {X Y A O K : Type} [Semiring O] [Semiring K]
  (l : X ↪ A) (r : Y ↪ A)

theorem padPair_map (M : Matrix X Y O) (g : O →+* K) :
    (padPair l r M).map g = padPair l r (M.map g) := by
  ext a b
  by_cases ha : a ∈ Set.range l
  · by_cases hb : b ∈ Set.range r
    · simp only [Matrix.map_apply,padPair,dite_eq_left ha,dite_eq_left hb]
    · simp only [Matrix.map_apply,padPair,dite_eq_left ha,dite_eq_right hb,map_zero]
  · simp only [Matrix.map_apply,padPair,dite_eq_right ha,map_zero]

theorem padPair_smul (M : Matrix X Y K) (c : K) :
    padPair l r (c • M) = c • padPair l r M := by
  ext a b
  by_cases ha : a ∈ Set.range l
  · by_cases hb : b ∈ Set.range r
    · simp only [Matrix.smul_apply,padPair,dite_eq_left ha,dite_eq_left hb]
    · simp only [Matrix.smul_apply,padPair,dite_eq_left ha,dite_eq_right hb,smul_zero]
  · simp only [Matrix.smul_apply,padPair,dite_eq_right ha,smul_zero]

end Holant.Oracle.Transfer.RegisteredCycle

namespace Holant.Pauli.Sites.Selection.Plan.Viewed

open Matrix Channel Cook.Directed Change Slot.Array Many.Local Oracle.Tour
open Oracle.Transfer.RegisteredCycle Channel.Filtration.Link
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed)
  {Ω : Type} {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied W f v)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))
  (hal : Aligned N.sides pin) (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)

theorem coverFormalEnd_injective {n : ℕ} (formal : AxisWire (W:=W) (pin:=pin) (Ω:=Ω) ↪ Fin n) :
    Function.Injective (B.coverFormalEnd edge formal) := by
  intro q z eq
  apply (B.axisPin edge).injective
  have keep := congrArg Prod.snd eq
  exact Prod.ext (formal.injective (congrArg Prod.fst eq)) keep

omit [DecidableEq D] in
theorem retainedPairPort_injective :
    Function.Injective (fun q : CoverRetainedPair x T × Bool =>
      (⟨q.1.1,(retainedPairPort x T q.1 q.2).val⟩ : AxisEnds (W:=W))) := by
  rintro ⟨p,b⟩ ⟨q,c⟩ eq
  have attach : Function.Injective (fun z : Σ u, ↥(retained x u) => (⟨z.1,z.2.val⟩ : AxisEnds (W:=W))) := by
    rintro ⟨u,i⟩ ⟨v,j⟩ eq
    have same : u = v := congrArg Sigma.fst eq
    subst v
    exact congrArg (Sigma.mk u) (Subtype.ext (eq_of_heq (Sigma.mk.inj eq).2))
  have same : (retainedPairRoster x T) (.inr (p,b)) = (retainedPairRoster x T) (.inr (q,c)) := by
    apply attach
    simpa only [retainedPairRoster_pair] using eq
  exact Sum.inr.inj ((retainedPairRoster x T).injective same)

section Local

variable {m : ℕ} (idx : B.KeptWire edge x ≃ Fin m)
  {A₀ : Type} (spin : ∀ e, B.numberedRetainedCarrier edge x idx e ↪ A₀)

def paddedRetainedTable {K : Type} [Zero K] (p : CoverRetainedPair x T) (b : Bool)
    (M : Matrix (RetainedPairCarrier p false) (RetainedPairCarrier p true) K) : Matrix A₀ A₀ K :=
  let wire := B.numberedRetainedEnds edge x h hal idx
  let l := B.numberedRetainedRead edge x h hal idx p.1 (retainedPairPort x T p false)
  let r := B.numberedRetainedRead edge x h hal idx p.1 (retainedPairPort x T p true)
  let L := spin (wire ⟨p.1,retainedPairPort x T p false⟩).1
  let R := spin (wire ⟨p.1,retainedPairPort x T p true⟩).1
  match b with
  | false => padPair L R (M.submatrix l r)
  | true => padPair R L (M.submatrix l r)ᵀ

abbrev paddedRetainedSource (p : CoverRetainedPair x T) (b : Bool) : Matrix A₀ A₀ ℂ :=
  B.paddedRetainedTable edge x h hal T idx spin p b (physicalRetainedPair p)

theorem paddedRetainedTable_smul (p : CoverRetainedPair x T) (b : Bool) (c : ℂ)
    (M : Matrix (RetainedPairCarrier p false) (RetainedPairCarrier p true) ℂ) :
    B.paddedRetainedTable edge x h hal T idx spin p b (c • M) =
      c • B.paddedRetainedTable edge x h hal T idx spin p b M := by
  let wire := B.numberedRetainedEnds edge x h hal idx
  let l := B.numberedRetainedRead edge x h hal idx p.1 (retainedPairPort x T p false)
  let r := B.numberedRetainedRead edge x h hal idx p.1 (retainedPairPort x T p true)
  let L := spin (wire ⟨p.1,retainedPairPort x T p false⟩).1
  let R := spin (wire ⟨p.1,retainedPairPort x T p true⟩).1
  cases b
  · exact padPair_smul L R (M.submatrix l r) c
  · exact padPair_smul R L (M.submatrix l r)ᵀ c

theorem paddedRetainedTable_map {O K : Type} [Semiring O] [Semiring K] (p : CoverRetainedPair x T)
    (b : Bool) (f : O →+* K) (M : Matrix (RetainedPairCarrier p false) (RetainedPairCarrier p true) O) :
    (B.paddedRetainedTable edge x h hal T idx spin p b M).map f =
      B.paddedRetainedTable edge x h hal T idx spin p b (M.map f) := by
  cases b <;> exact padPair_map _ _ _ _

variable {k : Type} [Field k] (ν : Descent.Place k) (table : IntegralRetainedTable ν x)

theorem paddedRetainedSource_reads (shape : RetainedSource (T:=T) ν table)
    (p : CoverRetainedPair x T) (base : RetainedPairWord p)
    (live : ν.reduce (table p.1 base) ≠ 0) (b : Bool) :
    Channel.Filtration.Link.Reads ν.A.subtype ν.reduce (B.paddedRetainedSource edge x h hal T idx spin p b)
      (B.paddedRetainedMatrix edge x h hal T idx ν table spin p base b) := by
  obtain ⟨c,_,hc⟩ := retainedSlice_source ν table p shape base live
  let wire := B.numberedRetainedEnds edge x h hal idx
  let l := B.numberedRetainedRead edge x h hal idx p.1 (retainedPairPort x T p false)
  let r := B.numberedRetainedRead edge x h hal idx p.1 (retainedPairPort x T p true)
  let L := spin (wire ⟨p.1,retainedPairPort x T p false⟩).1
  let R := spin (wire ⟨p.1,retainedPairPort x T p true⟩).1
  let S := (retainedSlice ν table p base).submatrix l r
  have hs : S.map ν.A.subtype = c • ((physicalRetainedPair p).submatrix l r) :=
    Matrix.ext fun i j => congrFun (congrFun hc (l i)) (r j)
  cases b
  · refine ⟨padPair L R S,c,?_,?_⟩
    · rw [padPair_map,hs,padPair_smul]
      rfl
    · rw [padPair_map]
      rfl
  · have ht : Sᵀ.map ν.A.subtype = c • ((physicalRetainedPair p).submatrix l r)ᵀ :=
      Matrix.ext fun i j => congrFun (congrFun hs j) i
    refine ⟨padPair R L Sᵀ,c,?_,?_⟩
    · rw [padPair_map,ht,padPair_smul]
      rfl
    · rw [padPair_map]
      rfl

theorem paddedRetainedSource_reads_at_port (shape : RetainedSource (T:=T) ν table)
    (p : CoverRetainedPair x T) (base : RetainedPairWord p)
    (live : ν.reduce (table p.1 base) ≠ 0) (b : Bool)
    (q : CoverRetainedPair x T) (c : Bool)
    (same : (⟨q.1,(retainedPairPort x T q c).val⟩ : AxisEnds (W:=W)) =
      ⟨p.1,(retainedPairPort x T p b).val⟩) :
    Channel.Filtration.Link.Reads ν.A.subtype ν.reduce (B.paddedRetainedSource edge x h hal T idx spin q c)
      (B.paddedRetainedMatrix edge x h hal T idx ν table spin p base b) := by
  have eq : (q,c) = (p,b) := retainedPairPort_injective x T same
  have hs := congrArg (fun q : CoverRetainedPair x T × Bool =>
    B.paddedRetainedSource edge x h hal T idx spin q.1 q.2) eq
  rw [hs]
  exact B.paddedRetainedSource_reads edge x h hal T idx spin ν table shape p base live b

theorem paddedRetainedMatrix_ne_zero (p : CoverRetainedPair x T) (base : RetainedPairWord p)
    (live : ν.reduce (table p.1 base) ≠ 0) (b : Bool) :
    B.paddedRetainedMatrix edge x h hal T idx ν table spin p base b ≠ 0 := by
  obtain ⟨a,b',hentry⟩ := B.numberedRetainedMatrix_live edge x h hal T idx ν table p base live b
  let wire := B.numberedRetainedEnds edge x h hal idx
  let l := spin (wire ⟨p.1,orientedRetainedPort x T p b false⟩).1
  let r := spin (wire ⟨p.1,orientedRetainedPort x T p b true⟩).1
  intro e
  have zero := congrFun (congrFun e (l a)) (r b')
  change padPair l r (B.numberedRetainedMatrix edge x h hal T idx ν table p base b) (l a) (r b') = 0 at zero
  rw [padPair_at] at zero
  exact hentry zero

end Local

variable [Fintype Ω] [DecidableEq Ω] {k : Type} [Field k]
  (ν : Descent.Place k) (table : IntegralRetainedTable ν x)
  {A₀ : Type} [Fintype A₀] [DecidableEq A₀]

theorem registered_guide_trace_of_native_reads {n : ℕ}
    (formal : AxisWire (W:=W) (pin:=pin) (Ω:=Ω) ↪ Fin n)
    (spin : ∀ e, B.numberedRetainedCarrier edge x (B.orderedRetainedNumber edge x formal) e ↪ A₀)
    (shape : RetainedSource (T:=T) ν table) {p : Oracle.Tour.Path n} (proper : p.Proper)
    (site : Fin (p.steps+1) → Ω × V) (left right : ∀ i, W.Positions (site i).2)
    (bond : ∀ i, (T (site i)).ready.Bond (left i) (right i))
    (enter : ∀ i, B.coverFormalEnd edge formal ⟨site i,left i⟩ = p.position i)
    (exit : ∀ i, Oracle.Tour.Pairing.flip (B.coverFormalEnd edge formal ⟨site i,right i⟩) =
      p.position (finRotate _ i)) (first : left 0 ∈ retained x (site 0))
    {Y : Type} [Fintype Y] (U : Fin (p.steps+1) → Matrix Y A₀ k) (V₀ : Fin (p.steps+1) → Matrix A₀ Y k)
    (native : Fin (p.steps+1) → Matrix A₀ A₀ k)
    (live : ∀ i, native i ≠ 0) (frame : ∀ i, V₀ i * U i * native i = native i)
    (read : ∀ i (q : CoverRetainedPair x T) (b : Bool),
      (⟨q.1,(retainedPairPort x T q b).val⟩ : AxisEnds (W:=W)) = ⟨site i,left i⟩ →
      (⟨q.1,(retainedPairPort x T q (!b)).val⟩ : AxisEnds (W:=W)) = ⟨site i,right i⟩ →
      Channel.Filtration.Link.Reads ν.A.subtype ν.reduce
        (B.paddedRetainedSource edge x h hal T (B.orderedRetainedNumber edge x formal) spin q b) (native i))
    (support : (∑ y : B.KeptWord edge x,
      ∏ u : Ω × V, ν.reduce (table u (B.keptRow edge x h hal y u))) ≠ 0) :
    (List.ofFn fun i => U i * native i * V₀ (finRotate _ i)).prod.trace ≠ 0 := by
  let idx := B.orderedRetainedNumber edge x formal
  refine B.registered_guide_trace edge x h hal T formal ν table spin shape proper site left right
    bond enter exit first U V₀ (fun i => U i * native i * V₀ (finRotate _ i)) ?_ support
  intro i q b hs ht base hbase
  have hs' : (⟨q.1,(retainedPairPort x T q b).val⟩ : AxisEnds (W:=W)) = ⟨site i,left i⟩ :=
    B.coverFormalEnd_injective edge formal (hs.trans (enter i).symm)
  have ht' : (⟨q.1,(retainedPairPort x T q (!b)).val⟩ : AxisEnds (W:=W)) = ⟨site i,right i⟩ :=
    B.coverFormalEnd_injective edge formal (by
      simpa only [Oracle.Tour.Pairing.flip_flip] using
        congrArg Oracle.Tour.Pairing.flip (ht.trans (exit i).symm))
  let M := B.paddedRetainedMatrix edge x h hal T idx ν table spin q base b
  obtain ⟨c,hc,he⟩ := (read i q b hs' ht').projective_of_same_source
    (B.paddedRetainedSource_reads edge x h hal T idx spin ν table shape q base hbase b)
    (live i) (B.paddedRetainedMatrix_ne_zero edge x h hal T idx spin ν table q base hbase b)
  change native i = c • M at he
  have cancel := frame i
  rw [he, Matrix.mul_smul] at cancel
  refine ⟨?_,c,hc,?_⟩
  · simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using congrArg (c⁻¹ • ·) cancel
  · rw [he,Matrix.mul_smul,Matrix.smul_mul]

end Holant.Pauli.Sites.Selection.Plan.Viewed
