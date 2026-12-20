import Holant.MachineFibreBondLayout
import Holant.MachineTransitionNativeFibreClear

/-! Pure wires keep the order inherited from the formal wire book.
Transport the selected coefficients through that embedding so that the
cycle test uses exactly the padded matrices of the placed fibre. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Channel.Filtration.Data.PhysicalLayout
open Oracle Oracle.Tour
open scoped Classical

variable {D : Type} {s : Data D} {a : ℕ} (G : PhysicalLayout s a)

private theorem pureBook_strict :
    StrictMono (fun i => (G.pureBook.order.symm i).val) := by
  have ordered : (Book.fin (s.formalSize a)).entries.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj h
    simpa [Book.fin,Book.ofEquiv,Fin.lt_def] using h
  have entries : (G.pureBook.entries.map Subtype.val).Pairwise (· < ·) := by
    change (G.pureBook.entries.map (fun i => id i.val)).Pairwise (· < ·)
    simp only [pureBook,Book.subset,List.attachWith_map_val,List.map_id_fun]
    exact ordered.filter _
  have pairs := List.pairwise_map.mp entries
  intro i j h
  exact List.pairwise_iff_get.mp pairs i j h

def pureEmbedding : Fin G.pureBook.entries.length ↪o Fin (s.formalSize a) :=
  OrderEmbedding.ofStrictMono _ G.pureBook_strict

theorem pureEmbedding_range (i : Fin (s.formalSize a)) :
    i ∈ Set.range G.pureEmbedding ↔ G.pure i := by
  constructor
  · rintro ⟨j,rfl⟩
    exact (G.pureBook.order.symm j).property
  · intro h
    exact ⟨G.pureBook.order ⟨i,h⟩,congrArg Subtype.val (G.pureBook.order.symm_apply_apply ⟨i,h⟩)⟩

theorem pureEmbedding_address (v : Fin (vertexCount (d := s))) (j : Fin (G.pureArity v))
    (b : Bool) :
    End.onWires G.pureEmbedding (G.pureAddress v j b) = G.pairEnd v j b :=
  Prod.ext (congrArg Subtype.val (G.pureBook.order.symm_apply_apply
    ⟨(G.pairEnd v j b).1,G.pairEnd_pure v j b⟩)) rfl

/-- Only the ports of the circle enter the pairing, independently of its spin widths. -/
def purePairing : Pairing G.pureBook.entries.length :=
  (show Circle (fun _ : Fin G.pureBook.entries.length => 1)
    (fun _ : Σ v,Fin (G.pureArity v) => Fin 1) (fun _ => Fin 1) from
      ⟨G.pureWiring,fun _ => .refl _,fun _ => .refl _⟩).pairing

theorem purePairing_join (u : End G.pureBook.entries.length) :
    End.onWires G.pureEmbedding (G.purePairing.join u) =
      G.join (End.onWires G.pureEmbedding u) := by
  obtain ⟨⟨⟨v,j⟩,b⟩,rfl⟩ := G.pureWiring.surjective u
  change End.onWires G.pureEmbedding (G.pureWiring
    ((G.pureWiring.symm (G.pureWiring (⟨v,j⟩,b))).1,
      !(G.pureWiring.symm (G.pureWiring (⟨v,j⟩,b))).2)) = _
  rw [G.pureWiring.symm_apply_apply]
  change End.onWires G.pureEmbedding (G.pureAddress v j (!b)) =
    G.join (End.onWires G.pureEmbedding (G.pureAddress v j b))
  rw [G.pureEmbedding_address,G.pureEmbedding_address]
  cases b <;> simp [pairEnd,G.twice]

theorem purePairing_advance (u : End G.pureBook.entries.length) :
    End.onWires G.pureEmbedding (G.purePairing.advance u) =
      formalFlip (G.join (End.onWires G.pureEmbedding u)) := by
  rw [← G.purePairing_join]
  rfl

theorem pureExtension_advance (u : FormalEnd s a) (hu : G.pure u.1) :
    (G.purePairing.extend G.pureEmbedding).advance u = formalFlip (G.join u) := by
  obtain ⟨t,rfl⟩ := (End.onWires_range G.pureEmbedding u).mpr ((G.pureEmbedding_range u.1).mpr hu)
  rw [Pairing.extend_advance,G.purePairing_advance]

end Holant.Channel.Filtration.Data.PhysicalLayout

namespace Holant.Channel.Filtration.Data.BondLayout
open Oracle.Tour

variable {D : Type} {s : Data D} {a : ℕ} (G : BondLayout s a)

theorem purePairing_match (u : End G.layout.pureBook.entries.length) (t : FormalEnd s a) :
    G.bond (End.onWires G.layout.pureEmbedding u) (formalFlip t) ↔
      End.onWires G.layout.pureEmbedding (G.layout.purePairing.advance u) = t := by
  rw [G.layout.purePairing_advance]
  let x := End.onWires G.layout.pureEmbedding u
  have live : G.IsPure x.1 := (G.layout.pureEmbedding_range x.1).mp (Set.mem_range_self u.1)
  change G.bond x (Pairing.flip t) ↔ Pairing.flip (G.mate x) = t
  constructor
  · intro h
    rw [G.mate_eq_of_bond h,Pairing.flip_flip]
  · rintro rfl
    rw [Pairing.flip_flip]
    exact G.mate_bond ((G.pure_mate x).mp live)

end Holant.Channel.Filtration.Data.BondLayout

namespace Holant.Oracle.Tour
open Matrix ClassicalSum.Cycle
open scoped Classical

variable {m n d : ℕ} {K L : Type} [Field K] [Field L]
  (e : Fin m ↪o Fin n) (f : K →+* L) (N : End m → Matrix (Fin d) (Fin d) K)

/-- Slots off the image are fixed by the extended pairing. Their identity
matrix has nonzero trace when the spin bound is below the characteristic. -/
def extendCoefficients (s : End n) : Matrix (Fin d) (Fin d) L :=
  if h : s ∈ Set.range (End.onWires e) then (N h.choose).map f else 1

theorem extendCoefficients_on (s : End m) :
    extendCoefficients e f N (End.onWires e s) = (N s).map f := by
  have h : End.onWires e s ∈ Set.range (End.onWires e) := Set.mem_range_self s
  rw [extendCoefficients,dite_eq_left h,End.onWires_injective e h.choose_spec]

theorem extendCoefficients_off {s : End n} (h : s.1 ∉ Set.range e) (hd : (d : L) ≠ 0) :
    (extendCoefficients e f N s).trace ≠ 0 := by
  rw [extendCoefficients,dite_eq_right (mt (End.onWires_range e s).mp h),Matrix.trace_one,Fintype.card_fin]
  exact hd

theorem extendCoefficients_trace (p : Path m) :
    Guide.trace (extendCoefficients e f N) (p.onWires e) = f (Guide.trace N p) := by
  let walk : Walk K := ⟨d,p.steps,N ∘ p.position⟩
  have eq : (walk.change f).value = f walk.value := by
    rw [Walk.value_correct,Walk.change_contraction,← Walk.value_correct]
  unfold Guide.trace
  simp only [Path.onWires,Function.comp_def,extendCoefficients_on]
  exact eq

end Holant.Oracle.Tour

namespace Holant.Oracle.Transfer.Local
open Matrix Tour ClassicalSum.Cycle ClassicalSum.Cycle.Transition
open scoped Classical

variable {X I K : Type} [Field K] {n b d : ℕ}
  (D : Local X I n b d K) (G : Guide n b) (label : End n → Fin b)
  (sector : End n → Matrix (Fin d) (Fin d) K)

def departure (s : End n) : Prop :=
  ∃ u v,G.go u = some v ∧ u.1 = s

/-- Guarded pages have no anchors at padded positions. Fill the anchors
where no test can start, so that the total visit interface applies. -/
def completeAnchors : Local X I n b d K where
  initial s := if departure G s then D.initial s else [(label s,label s,Y (sector s))]
  options := D.options
  enter s x := if departure G s then D.enter s x else some (label s,label s,Y (sector s))
  action := D.action
  scope := D.scope

theorem completeAnchors_data (p : Tour.Path n) (hp : G.Permits p) :
    (D.completeAnchors G label sector).data p = D.data p := by
  obtain ⟨u,v,h,hs,_⟩ := hp 0
  have start : departure G (p.position 0) := ⟨u,v,h,hs⟩
  simp only [data,completeAnchors,ite_eq_left start]

theorem completeAnchors_trials [DecidableEq K] (π : Equiv.Perm (Fin d × Fin d)) (x : X) :
    (∀ i,(((D.completeAnchors G label sector).batchRegrouped G π).trial i).accepts x) ↔
      ∀ i,((D.batchRegrouped G π).trial i).accepts x := by
  change (∀ i : Fin G.tickets.length,
    (((D.completeAnchors G label sector).data (G.routeAt i)).schedule.withTerminal
      (terminalRegrouped π)).accepts x) ↔
    ∀ i : Fin G.tickets.length,((D.data (G.routeAt i)).schedule.withTerminal
      (terminalRegrouped π)).accepts x
  exact forall_congr' fun i => by
    rw [D.completeAnchors_data G label sector (G.routeAt i) (G.permits (G.good i))]

def selectedVisits (x : X) (transfer : End n → End n → Box d K)
    (pure : End n → End n → Prop) (seen : D.supported x)
    (start : ∀ s,departure G s → D.enter s x = some (label s,label s,Y (sector s)))
    (option : ∀ s t,(∃ u v,G.go u = some v ∧ u.1 = s ∧ v.1 = t) →
      D.action s t x = some (label s,label t,transfer s t))
    (step : ∀ s t,(∃ u v,G.go u = some v ∧ u.1 = s ∧ v.1 = t) →
      ∃ M,Step (sector s) (sector t) M (transfer s t) (pure s t)) :
    ActualVisits (D.completeAnchors G label sector) G x where
  label := label
  sector := sector
  transfer := transfer
  pure := pure
  seen := by
    refine ⟨?_,seen.2⟩
    intro s t h
    by_cases hs : departure G s
    · simp only [completeAnchors,ite_eq_left hs] at h ⊢
      exact seen.1 s t h
    · simp only [completeAnchors,ite_eq_right hs,Option.some.injEq,List.mem_singleton] at h ⊢
      exact h.symm
  initial s := by
    by_cases hs : departure G s
    · simpa only [completeAnchors,ite_eq_left hs] using start s hs
    · simp only [completeAnchors,ite_eq_right hs]
  option := option
  step := step

end Holant.Oracle.Transfer.Local

namespace Holant.Oracle.Transfer.ActualVisits
open Matrix Tour

variable {X I K L : Type} [Field K] [Field L] {m n b r d : ℕ}
  {D : Local X I n b r L} {G : Guide n b} {x : X}
  (A : ActualVisits D G x) (P : Pairing m) (e : Fin m ↪o Fin n)
  (f : K →+* L) (N : End m → Matrix (Fin d) (Fin d) K)

/-- Use the labelled pure wires of the current assignment as the possible
starting states. Subsequent choices of the representative may have other
labels, so predictability is only restricted at the initial position. -/
def attachPairing (hd : (d : L) ≠ 0)
    (R : Guide.Rule n b) (active : Station n b → Prop)
    (rep : G.Representative R) (predict : Guide.Predictable R active)
    (starting : ∀ s,active (End.onWires e s,A.label (End.onWires e s)))
    (legal : ∀ s t,A.pure s t → R (s,A.label s) (t,A.label t))
    (paired : ∀ s t,A.pure (End.onWires e s) t ↔ End.onWires e (P.advance s) = t)
    (entry : End n → End n → Matrix (Fin d) (Fin d) L)
    (coeff : ∀ s,entry (End.onWires e s) (End.onWires e (P.advance s)) = (N s).map f)
    (registered : ∀ p : Tour.Path n,p.Proper → G.Permits p → (p.position 0).1 ∉ Set.range e →
      (∀ i,A.pure (p.position i) (p.position (finRotate _ i))) →
      (List.ofFn fun i => entry (p.position i) (p.position (finRotate _ i))).prod.trace ≠ 0) :
    NativeActual D G x (P.extend e) (extendCoefficients e f N) where
  toActualVisits := A
  rule := R
  active z := z.1.1 ∈ Set.range e ∧ z.2 = A.label z.1
  entry := entry
  representative := rep
  predictable z hz := by
    obtain ⟨s,l⟩ := z
    change s.1 ∈ Set.range e ∧ l = A.label s at hz
    obtain ⟨h,rfl⟩ := hz
    obtain ⟨u,rfl⟩ := (End.onWires_range e s).mpr h
    exact predict _ (starting u)
  successor s hs := by
    obtain ⟨u,rfl⟩ := (End.onWires_range e s).mpr hs.1
    rw [Pairing.extend_advance]
    exact ⟨⟨Set.mem_range_self (P.advance u).1,rfl⟩,legal _ _ ((paired u _).mpr rfl)⟩
  matchStep s t hs := by
    obtain ⟨u,rfl⟩ := (End.onWires_range e s).mpr hs.1
    rw [Pairing.extend_advance]
    exact paired u t
  coefficient s hs := by
    obtain ⟨u,rfl⟩ := (End.onWires_range e s).mpr hs.1
    rw [Pairing.extend_advance,extendCoefficients_on]
    exact coeff u
  inactive s hs := by
    have outside : s.1 ∉ Set.range e := fun h => hs ⟨h,rfl⟩
    exact ⟨P.extend_fixed e s outside,extendCoefficients_off e f N outside hd⟩
  registered p hp permit off := registered p hp permit (fun h => off ⟨h,rfl⟩)

end Holant.Oracle.Transfer.ActualVisits

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed
open Matrix Oracle Oracle.Tour ClassicalSum ClassicalSum.Cycle

variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
  {p d w : ℕ} [CharP L p] {B : Fibre K} {c : B.Valid d w Ω}
  {θ : L →ₐ[K] Ω} {hp : d < p} (F : Placed c θ hp)
  {J : Type} {b : ℕ} (names : F.A.register.Naming J d b)
  {X I : Type} {n t r : ℕ} [DecidableEq L]
  {D : Transfer.Local X I n t r L} {G : Guide n t} {x : X}

def cycleEntries (e : Fin B.n ↪o Fin n) : End n → Matrix (Fin d) (Fin d) L :=
  extendCoefficients e (algebraMap K L) (B.circle.pairing.pad B.w (B.circle.arc (B.matrices F.z)) d)

theorem clear_iff_embedded (e : Fin B.n ↪o Fin n)
    (R : Transfer.NativeActual D G x (B.circle.pairing.extend e) (F.cycleEntries e))
    (π : Equiv.Perm (Fin r × Fin r)) (native : R.NativeTrace π)
    (outside : ∀ s,s.1 ∉ Set.range e → ¬R.activeAt s) :
    Block.clear (some (F.block names)) ↔ ∀ i,((D.batchRegrouped G π).trial i).accepts x := by
  apply F.clear_iff_native_guide names e R π native outside
  intro N j
  rw [cycleEntries,extendCoefficients_trace,map_ne_zero_iff _ (algebraMap K L).injective]

end Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed
