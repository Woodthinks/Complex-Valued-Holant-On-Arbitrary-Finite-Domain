import Holant.ClassicalRoutePhysicalMenu
import Holant.ClassicalRouteReference
import Holant.ClassicalRouteSpinComparison

/-! Every nonzero numbered key of a physical anchor or visit carries
its actual slot coefficient. Matching ordinals identify the same
physical sector, so these witnesses compose along prefix schedules. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Channel Cook.Directed ClassicalSum.Cycle ClassicalSum.Cycle.Transition
  Slot.Toral Slot.Hilbert Oracle.Transfer Route
open scoped Classical

variable {α D V : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle α} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} (W : N.Selection)
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}

abbrev PhysicalKey (D : Type) [Fintype D] := Key (Fintype.card D) (Fintype.card (D × D)) ℂ

def NumberedRow (f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ) (s t : W.Formal)
    (z : PhysicalKey D) : Prop :=
  ∃ (a : (W.item s.1).J) (b : (W.item t.1).J),
    W.blockNumbers s.1 a = z.1 ∧ W.blockNumbers t.1 b = z.2.1 ∧
      W.ActualRow f (pointAt s a) (pointAt t b) (unnumberTransfer (matrixAlphabet D) z.2.2)

omit [DecidableEq D] [Nonempty D] in
private theorem unnumber_mul (A B : Box (Fintype.card (D × D)) ℂ) :
    unnumberTransfer (matrixAlphabet D) (A * B) =
      unnumberTransfer (matrixAlphabet D) A * unnumberTransfer (matrixAlphabet D) B :=
  (Matrix.submatrix_mul_equiv A B _ _ _).symm

omit [DecidableEq D] in
theorem NumberedRow.comp {s t u : W.Formal} {a b : PhysicalKey D} (hf : W.Flat f)
    (ha : W.NumberedRow f s t a) (hb : W.NumberedRow f t u b) (same : a.2.1 = b.1) :
    W.NumberedRow f s u (multiply a b) := by
  obtain ⟨x,y,hx,hy,hA⟩ := ha
  obtain ⟨y',z,hy',hz,hB⟩ := hb
  have e : y = y' := (W.blockNumbers t.1).injective (hy.trans (same.trans hy'.symm))
  subst y'
  refine ⟨x,z,hx,hz,?_⟩
  change W.ActualRow f _ _ (unnumberTransfer (matrixAlphabet D) (a.2.2 * b.2.2))
  rw [unnumber_mul]
  exact hA.comp hf hB

omit [DecidableEq D] in
theorem NumberedRow.closed {s : W.Formal} {a : PhysicalKey D} (h : W.NumberedRow f s s a)
    (same : a.1 = a.2.1) :
    ∃ (z : (W.item s.1).J), W.blockNumbers s.1 z = a.1 ∧
      W.ActualRow f (pointAt s z) (pointAt s z) (unnumberTransfer (matrixAlphabet D) a.2.2) := by
  obtain ⟨x,y,hx,hy,actual⟩ := h
  have eq : x = y := (W.blockNumbers s.1).injective (hx.trans (same.trans hy.symm))
  subst y
  exact ⟨x,hx,actual⟩

theorem routeAnchor_actual (H : Pauli.Physical S) (s : W.Formal)
    {z : PhysicalKey D} (h : z ∈ (W.routeAnchor H s).keys) : W.NumberedRow f s s z := by
  obtain ⟨a,ha⟩ := (W.routeAnchor H s).mem_keys z |>.mp h
  change (W.routeAnchor H s).key (a : (W.item s.1).J) = some z at ha
  have eq := Option.some.inj (ha.symm.trans (W.routeAnchor_key H s a))
  subst z
  refine ⟨a,a,rfl,rfl,?_⟩
  let e := matrixAlphabet D
  let x := pointAt s a
  have hu : W.routeProjections s (W.blockNumbers s.1 a) = (W.edgeSectors s a).submatrix e e :=
    Route.padSectors_name (W.blockNumbers s.1) e a
  have hy : Y ((W.edgeSectors s a).submatrix e e) =
      (Y (W.edgeSectors s a)).submatrix (e.prodCongr e) (e.prodCongr e) := rfl
  rw [hu,hy,show unnumberTransfer e ((Y (W.edgeSectors s a)).submatrix (e.prodCongr e) (e.prodCongr e)) =
    Y (W.edgeSectors s a) from submatrix_inverse e _]
  have hOne : W.embedded (x := x) (y := x) (1 : Op (SpaceAt x)) = W.pointSpace x := by
    rw [embedded_loop,action_one]
    change Channel.expand (W.pointLift x) 1 = Slot.Hilbert.space ((W.item x.1).L.position x.2.2 x.2.1)
    rw [Channel.expand,Matrix.mul_one,Slot.Hilbert.space]
  have hAdj : (W.pointSpace x)ᴴ = W.pointSpace x := (W.edgeSectors_sectors s).adj a
  refine Or.inl ⟨1,.refl _,?_⟩
  change Y (W.pointSpace x) = W.liftMap (1 : Op (SpaceAt x))
  rw [liftMap,hOne,hAdj]

theorem routeVisit_actual (H : Pauli.Physical S) (hf : W.Flat f) (he : ∀ p,N.e p = Equiv.refl D)
    (v : V) (i j : W.Positions v) (hne : i ≠ j) {z : PhysicalKey D}
    (h : z ∈ (W.routeVisit H hf he v i j hne).keys) :
    W.NumberedRow f ⟨⟨v,i.1⟩,i.2⟩ (W.oppositeFormal he ⟨⟨v,j.1⟩,j.2⟩) z := by
  let R := W.routeVisit H hf he v i j hne
  let T := W.visitRows H hf he v i j hne
  let e := matrixAlphabet D
  obtain ⟨a,ha⟩ := R.mem_keys z |>.mp h
  have live : R.maps a ≠ 0 := by
    intro hm
    simp [OpenRows.key,hm] at ha
  have shape : (R.a a,R.b a,R.maps a) = z := by
    unfold OpenRows.key at ha
    simp only [live,↓reduceIte] at ha
    exact Option.some.inj ha
  subst z
  have live' : W.ketAt f v a ≠ 0 := by
    intro dead
    apply live
    change (T.maps a).submatrix (e.prodCongr e) (e.prodCongr e) = 0
    change (W.transition f v i j a).submatrix (e.prodCongr e) (e.prodCongr e) = 0
    rw [W.transition_inactive i j a hne dead]
    rfl
  refine ⟨a i.1,T.b a,rfl,rfl,?_⟩
  change W.ActualRow f (W.point v a i)
    (pointAt (W.oppositeFormal he ⟨⟨v,j.1⟩,j.2⟩) (T.b a))
    (unnumberTransfer e ((T.maps a).submatrix (e.prodCongr e) (e.prodCongr e)))
  rw [show unnumberTransfer e ((T.maps a).submatrix (e.prodCongr e) (e.prodCongr e)) = T.maps a from
    submatrix_inverse e _]
  exact visitRows_actual (he := he) H hf v i j hne a live'

end Holant.Pauli.Sites.Selection
