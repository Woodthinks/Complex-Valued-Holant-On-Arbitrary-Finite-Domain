import Holant.ClassicalRouteActualHistory
import Holant.ClassicalRoutePhysicalReads

/-! Number the complex history by the names produced at the terminal
scan, keeping the physical anchor and every transfer unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Channel Cook.Directed ClassicalSum.Cycle ClassicalSum.Cycle.Transition
  Slot.Toral Slot.Hilbert Oracle.Transfer Route
open scoped Classical

variable {α D V X : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle α} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {he : ∀ p,N.e p = Equiv.refl D} {b n : ℕ}

abbrev BlockNames (W : N.Selection) (b : ℕ) := ∀ s : W.Formal,(W.item s.1).J ↪ Fin b

variable (name : BlockNames W b)

abbrev namedProjections (s : W.Formal) :=
  Route.padSectors (W.edgeSectors s) (name s) (matrixAlphabet D)

def namedAnchor (H : Pauli.Physical S) (s : W.Formal) :
    OpenRows S (W.routePlacement s) (W.routePlacement s) (namedProjections name s) (namedProjections name s) :=
  (W.anchorFormal H s).numbered (matrixAlphabet D) (name s) (name s)

theorem namedAnchor_key (H : Pauli.Physical S) (s : W.Formal) (j : (W.item s.1).J) :
    (namedAnchor name H s).key j = some (name s j,name s j,
      ClassicalSum.Cycle.Transition.Y (namedProjections name s (name s j))) := by
  let e := matrixAlphabet D
  let Q := (W.edgeSectors s j).submatrix e e
  have support : ClassicalSum.Cycle.Transition.Support Q := by
    have h := Pauli.Slot.Hilbert.legal ((W.item s.1).L.position_iso s.2 j)
    refine ⟨?_,?_⟩
    · change (W.edgeSectors s j).submatrix e e * (W.edgeSectors s j).submatrix e e = _
      have square := h.square
      change W.edgeSectors s j * W.edgeSectors s j = W.edgeSectors s j at square
      rw [Matrix.submatrix_mul_equiv (W.edgeSectors s j) (W.edgeSectors s j) e e e,square]
    · intro zero
      apply h.unit
      exact (e.sum_comp (fun k => W.edgeSectors s j k k)).symm.trans zero
  have step : ClassicalSum.Cycle.Transition.Step Q Q Q
      (ClassicalSum.Cycle.Transition.Y Q) True :=
    ⟨support,support,fun _ => ⟨Q,⟨support.square,support.square,support.square,support.square⟩,rfl⟩,
      fun h => (h trivial).elim⟩
  change (if ClassicalSum.Cycle.Transition.Y Q = 0 then none else
    some (name s j,name s j,ClassicalSum.Cycle.Transition.Y Q)) = _
  rw [ite_eq_right (Route.map_live step),namedProjections,Route.padSectors_name]

def NumberedVisit.named (H : Pauli.Physical S) (hf : W.Flat f)
    {s t : W.Formal} (v : NumberedVisit W he s t) :
    OpenRows S (W.routePlacement s) (W.routePlacement t) (namedProjections name s) (namedProjections name t) := by
  rcases v with ⟨v,i,j,different,source,target⟩
  subst s
  subst t
  exact (W.visitRows H hf he v i j different).numbered (matrixAlphabet D) (name _) (name _)

def NamedRow (s t : W.Formal) (z : Key b (Fintype.card (D × D)) ℂ) : Prop :=
  ∃ (a : (W.item s.1).J) (c : (W.item t.1).J),
    name s a = z.1 ∧ name t c = z.2.1 ∧
      W.ActualRow f (pointAt s a) (pointAt t c) (unnumberTransfer (matrixAlphabet D) z.2.2)

omit [DecidableEq D] in
theorem NamedRow.comp {s t u : W.Formal} {a c : Key b (Fintype.card (D × D)) ℂ} (hf : W.Flat f)
    (ha : NamedRow (f := f) name s t a) (hc : NamedRow (f := f) name t u c) (same : a.2.1 = c.1) :
    NamedRow (f := f) name s u (multiply a c) := by
  obtain ⟨i,j,hi,hj,hA⟩ := ha
  obtain ⟨j',k,hj',hk,hB⟩ := hc
  have e : j = j' := (name t).injective (hj.trans (same.trans hj'.symm))
  subst j'
  refine ⟨i,k,hi,hk,?_⟩
  change W.ActualRow f _ _ (unnumberTransfer (matrixAlphabet D) (a.2.2 * c.2.2))
  rw [show unnumberTransfer (matrixAlphabet D) (a.2.2 * c.2.2) =
      unnumberTransfer (matrixAlphabet D) a.2.2 * unnumberTransfer (matrixAlphabet D) c.2.2 from
    (Matrix.submatrix_mul_equiv _ _ _ _ _).symm]
  exact hA.comp hf hB

omit [DecidableEq D] in
theorem NamedRow.closed {s : W.Formal} {a : Key b (Fintype.card (D × D)) ℂ}
    (h : NamedRow (f := f) name s s a) (same : a.1 = a.2.1) :
    ∃ j : (W.item s.1).J,name s j = a.1 ∧
      W.ActualRow f (pointAt s j) (pointAt s j) (unnumberTransfer (matrixAlphabet D) a.2.2) := by
  obtain ⟨i,j,hi,hj,actual⟩ := h
  have eq : i = j := (name s).injective (hi.trans (same.trans hj.symm))
  subst j
  exact ⟨i,hi,actual⟩

theorem namedAnchor_actual (H : Pauli.Physical S) (s : W.Formal)
    {z : Key b (Fintype.card (D × D)) ℂ} (h : z ∈ (namedAnchor name H s).keys) :
    NamedRow (f := f) name s s z := by
  obtain ⟨a,ha⟩ := (namedAnchor name H s).mem_keys z |>.mp h
  have eq := Option.some.inj (ha.symm.trans (namedAnchor_key name H s a))
  subst z
  refine ⟨a,a,rfl,rfl,?_⟩
  let e := matrixAlphabet D
  let x := pointAt s a
  change W.ActualRow f x x (unnumberTransfer e (ClassicalSum.Cycle.Transition.Y (namedProjections name s (name s a))))
  have hsector : namedProjections name s (name s a) = (W.edgeSectors s a).submatrix e e :=
    Route.padSectors_name (P := W.edgeSectors s) (name s) e a
  rw [hsector]
  have hy : ClassicalSum.Cycle.Transition.Y ((W.edgeSectors s a).submatrix e e) =
      (ClassicalSum.Cycle.Transition.Y (W.edgeSectors s a)).submatrix (e.prodCongr e) (e.prodCongr e) := rfl
  rw [hy,show unnumberTransfer e ((ClassicalSum.Cycle.Transition.Y (W.edgeSectors s a)).submatrix
    (e.prodCongr e) (e.prodCongr e)) = ClassicalSum.Cycle.Transition.Y (W.edgeSectors s a) from
      submatrix_inverse e _]
  have one : W.embedded (x := x) (y := x) (1 : Channel.Op (SpaceAt x)) = W.pointSpace x := by
    rw [embedded_loop,action_one]
    change Channel.expand (W.pointLift x) 1 = Slot.Hilbert.space ((W.item x.1).L.position x.2.2 x.2.1)
    rw [Channel.expand,Matrix.mul_one,Slot.Hilbert.space]
  have adj : (W.pointSpace x)ᴴ = W.pointSpace x := (W.edgeSectors_sectors s).adj a
  refine Or.inl ⟨1,.refl _,?_⟩
  change ClassicalSum.Cycle.Transition.Y (W.pointSpace x) = W.liftMap (1 : Channel.Op (SpaceAt x))
  rw [liftMap,one,adj]

theorem NumberedVisit.named_actual (H : Pauli.Physical S) (hf : W.Flat f)
    {s t : W.Formal} (visit : NumberedVisit W he s t)
    {z : Key b (Fintype.card (D × D)) ℂ} (h : z ∈ (visit.named name H hf).keys) :
    NamedRow (f := f) name s t z := by
  rcases visit with ⟨v,i,j,hij,hs,ht⟩
  subst s
  subst t
  let R := (NumberedVisit.mk v i j hij rfl rfl : NumberedVisit W he _ _).named name H hf
  let T := W.visitRows H hf he v i j hij
  let e := matrixAlphabet D
  obtain ⟨a,ha⟩ := R.mem_keys z |>.mp h
  have live : R.maps a ≠ 0 := by
    intro zero
    simp [OpenRows.key,zero] at ha
  have shape : (R.a a,R.b a,R.maps a) = z := by
    unfold OpenRows.key at ha
    simp only [live,↓reduceIte] at ha
    exact Option.some.inj ha
  subst z
  have live' : W.ketAt f v a ≠ 0 := by
    intro zero
    apply live
    change (W.transition f v i j a).submatrix (e.prodCongr e) (e.prodCongr e) = 0
    rw [W.transition_inactive i j a hij zero]
    rfl
  refine ⟨a i.1,T.b a,rfl,rfl,?_⟩
  change W.ActualRow f (W.point v a i)
    (pointAt (W.oppositeFormal he ⟨⟨v,j.1⟩,j.2⟩) (T.b a))
    (unnumberTransfer e ((T.maps a).submatrix (e.prodCongr e) (e.prodCongr e)))
  unfold unnumberTransfer
  rw [submatrix_inverse]
  exact visitRows_actual (he := he) H hf v i j hij a live'

namespace NumberedHistory

variable (path : NumberedHistory W he n) (H : Pauli.Physical S) (hf : W.Flat f)

abbrev namedStart := namedAnchor name H (path.site 0)
abbrev namedStep (i : Fin (n+1)) := (path.visit i).named name H hf

variable (enter : X → (path.namedStart name H).labels) (visit : ∀ i,X → (path.namedStep name H hf i).labels)

def namedSchedule : Visits X b (Fintype.card (D × D)) ℂ n where
  initial := (path.namedStart name H).keys
  options i := (path.namedStep name H hf i).keys
  enter := (path.namedStart name H).key ∘ enter
  action i := (path.namedStep name H hf i).key ∘ visit i

def namedLists : Lists S (path.namedSchedule name H hf enter visit).schedule :=
  listsOfRows (site := W.routePlacement ∘ path.site) (E := namedProjections name ∘ path.site)
    (path.namedStart name H) (path.namedStep name H hf) enter visit

def namedMenus : Menus (path.namedLists name H hf enter visit) :=
  menusOfRows (site := W.routePlacement ∘ path.site) (E := namedProjections name ∘ path.site)
    (path.namedStart name H) (path.namedStep name H hf) enter visit
    (fun i a b => Route.padSectors_orth (W.edgeSectors_sectors (path.site i))
      (name (path.site i)) (matrixAlphabet D) a b)

theorem named_reaches_actual {i : Fin ((path.namedSchedule name H hf enter visit).schedule.steps+1)}
    {a : Key b (Fintype.card (D × D)) ℂ}
    (h : (path.namedSchedule name H hf enter visit).schedule.Reaches i a) :
    NamedRow (f := f) name (path.site 0) (path.site i) a := by
  induction h with
  | start key => exact namedAnchor_actual name H _ key
  | @next i a b _ branch equal ih =>
    exact NamedRow.comp name hf ih ((path.visit i).named_actual name H hf branch) equal

theorem named_closed_row (closed : path.site (Fin.last _) = path.site 0)
    {a : Key b (Fintype.card (D × D)) ℂ}
    (h : (path.namedSchedule name H hf enter visit).schedule.Reaches (Fin.last _) a)
    (same : a.1 = a.2.1) :
    ∃ j : (W.item (path.site 0).1).J,name (path.site 0) j = a.1 ∧
      W.ActualRow f (pointAt (path.site 0) j) (pointAt (path.site 0) j)
        (unnumberTransfer (matrixAlphabet D) a.2.2) := by
  have row := path.named_reaches_actual name H hf enter visit h
  change NamedRow (f := f) name (path.site 0) (path.site (Fin.last (n+1))) a at row
  rw [closed] at row
  exact row.closed name same

theorem named_fit_start :
    Placement.Order (Pauli.Physical.matrices (N.position (path.site 0).1))
      ((path.namedLists name H hf enter visit).site 0) (matrixAlphabet D).symm :=
  path.fit_start

end NumberedHistory
end Holant.Pauli.Sites.Selection
