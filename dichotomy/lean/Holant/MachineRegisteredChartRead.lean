import Holant.MachineFiniteWindow
import Holant.MachineRegisteredNaming
import Holant.MachineFibrePhysicalPackets

/-! Read a searched Weyl line as a matrix using only the table window.
Its bounded sum enumerates one coordinate of the local group. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Weyl.Table
open Matrix Quadratic
open scoped Classical

section Varying

variable {X : Type} {D K : X → Type} [∀ x,Fintype (D x)] [∀ x,Field (K x)]
  {d : ℕ} {enc : X → Word} {e : Index K} {T : ∀ x,Table d (D x) (K x)}
  (h : Window enc e T) (ops : e.RingOps false (fun _ => True) enc)
  (a : ∀ x,(T x).tag.1.T) (b : ∀ x,(T x).tag.2.T)
  (ha : Counts enc (fun x => (Fintype.equivFin _ (a x)).val))
  (hb : Counts enc (fun x => (Fintype.equivFin _ (b x)).val))
  (i j : ∀ x,D x)
  (hi : Counts enc (fun x => (Fintype.equivFin _ (i x)).val))
  (hj : Counts enc (fun x => (Fintype.equivFin _ (j x)).val))

include h ops ha hb hi hj in
theorem read_op_entry :
    e.Val enc (fun x => op (T x).P (T x).U (T x).V (a x,b x) (i x) (j x)) := by
  let count (x : X) := Fintype.card (T x).tag.1.T
  have length : Counts enc count := h.tag.number (fun t => Fintype.card t.1.T)
  let coord (x : X) (r : Fin (count x)) := (Fintype.equivFin (T x).tag.1.T).symm r
  have sum := ops.sumFin length (f := fun x r =>
    (T x).U (i x) (coord x r + a x) * (T x).P.val (b x) (coord x r) *
      (T x).V (coord x r) (j x)) (by
    intro Y code t r ht hr
    let z (y : Y) := coord (t y) (r y)
    have hz : Counts code (fun y => (Fintype.equivFin _ (z y)).val) := by
      simpa only [z,coord,Equiv.apply_symm_apply] using hr
    have va := (h.read t ht).letter id z (fun y => a (t y)) (fun y => b (t y))
      (fun _ => false) (.identity _) hz (ha.read t ht) (hb.read t ht) (Known.const _ false)
    have left := (h.read t ht).matrix id (fun y => i (t y)) (fun y => z y + a (t y))
      (.identity _) (hi.read t ht) va.1
    have right := (h.read t ht).matrix id (fun y => j (t y)) z
      (.identity _) (hj.read t ht) hz
    exact (ops.read t ht).mul ((ops.read t ht).mul left.1 va.2) right.2)
  refine sum.cong fun x => ?_
  change (∑ r : Fin (count x),
    (T x).U (i x) (coord x r + a x) * (T x).P.val (b x) (coord x r) *
      (T x).V (coord x r) (j x)) = _
  rw [← (Fintype.equivFin (T x).tag.1.T).sum_comp]
  unfold op Characters.action
  simp only [coord,Equiv.symm_apply_apply,Matrix.mul_apply,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_eq_single_of_mem (z + a x) (Finset.mem_univ _)]
  · simp [Characters.line]
  · intro t _ ne
    simp [Characters.line,ne]

end Varying

variable {X D : Type} [Fintype D] [DecidableEq D] {d : ℕ}
  {K : X → Type} [∀ x,Field (K x)] {enc : X → Word} {e : Index K}
  {T : ∀ x,Table d D (K x)} (h : Window enc e T)
  (ops : e.RingOps false (fun _ => True) enc)
  (a : ∀ x,(T x).tag.1.T) (b : ∀ x,(T x).tag.2.T)
  (ha : Counts enc (fun x => (Fintype.equivFin _ (a x)).val))
  (hb : Counts enc (fun x => (Fintype.equivFin _ (b x)).val))

omit [DecidableEq D] in
include h ops ha hb in
theorem read_op : MatRead enc e (fun x => op (T x).P (T x).U (T x).V (a x,b x)) := by
  intro i j
  let count (x : X) := Fintype.card (T x).tag.1.T
  have length : Counts enc count := h.tag.number (fun t => Fintype.card t.1.T)
  let coord (x : X) (r : Fin (count x)) := (Fintype.equivFin (T x).tag.1.T).symm r
  have sum := ops.sumFin length (f := fun x r =>
    (T x).U i (coord x r + a x) * (T x).P.val (b x) (coord x r) *
      (T x).V (coord x r) j) (by
    intro Y code t r ht hr
    let z (y : Y) := coord (t y) (r y)
    have hz : Counts code (fun y => (Fintype.equivFin _ (z y)).val) := by
      simpa only [z,coord,Equiv.apply_symm_apply] using hr
    have va := (h.read t ht).letter id z (fun y => a (t y)) (fun y => b (t y))
      (fun _ => false) (.identity _) hz (ha.read t ht) (hb.read t ht) (Known.const _ false)
    have left := (h.read t ht).matrix id (fun _ => i) (fun y => z y + a (t y))
      (.identity _) (.const _ (Fintype.equivFin D i).val) va.1
    have right := (h.read t ht).matrix id (fun _ => j) z
      (.identity _) (.const _ (Fintype.equivFin D j).val) hz
    exact (ops.read t ht).mul ((ops.read t ht).mul left.1 va.2) right.2)
  refine sum.cong fun x => ?_
  change (∑ r : Fin (count x),
    (T x).U i (coord x r + a x) * (T x).P.val (b x) (coord x r) *
      (T x).V (coord x r) j) = _
  rw [← (Fintype.equivFin (T x).tag.1.T).sum_comp]
  unfold op Characters.action
  simp only [coord,Equiv.symm_apply_apply,Matrix.mul_apply,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_eq_single_of_mem (z + a x) (Finset.mem_univ _)]
  · simp [Characters.line]
  · intro t _ ne
    simp [Characters.line,ne]

end Holant.Oracle.Chart.Weyl.Table

namespace Holant.Oracle.Chart.Weyl
open Matrix
open scoped Classical

variable {X : Type} {D K : X → Type} [∀ x,Fintype (D x)] [∀ x,DecidableEq (D x)]
  [∀ x,Field (K x)] {enc : X → Word} {e : Index K}
  {Q : ∀ x,Matrix (D x × D x) (D x × D x) (K x)}
  {T : ∀ x,Matrix (D x) (D x) (K x)}
  (ops : e.RingOps false (fun _ => True) enc)
  (width : Counts enc (fun x => Fintype.card (D x)))
  (readQ : ∀ {Y : Type} {code : Y → Word} (r : Y → X)
    (i j k l : ∀ y,D (r y)), Computes code (fun y => enc (r y)) →
    Counts code (fun y => (Fintype.equivFin _ (i y)).val) →
    Counts code (fun y => (Fintype.equivFin _ (j y)).val) →
    Counts code (fun y => (Fintype.equivFin _ (k y)).val) →
    Counts code (fun y => (Fintype.equivFin _ (l y)).val) →
    (e.pull r).Val code (fun y => Q (r y) (i y,j y) (k y,l y)))
  (readT : ∀ {Y : Type} {code : Y → Word} (r : Y → X)
    (i j : ∀ y,D (r y)), Computes code (fun y => enc (r y)) →
    Counts code (fun y => (Fintype.equivFin _ (i y)).val) →
    Counts code (fun y => (Fintype.equivFin _ (j y)).val) →
    (e.pull r).Val code (fun y => T (r y) (i y) (j y)))

include ops width readQ readT in
omit [(x : X) → DecidableEq (D x)] in
/-- Check one packet projector against one searched line on a varying
physical carrier. The two matrix-space coordinates are read through
their ordinal names, including for loop incidences. -/
theorem packet_fixed_test_varying :
    Tests enc (fun x => Q x *ᵥ flat (T x) = flat (T x)) := by
  let count (x : X) := Fintype.card (D x)
  let total (x : X) := count x * count x
  have hn : Counts enc total := width.mul width
  let coord (x : X) (j : Fin (total x)) : D x × D x :=
    ((Fintype.equivFin (D x)).symm ((finProdFinEquiv.symm j).1),
     (Fintype.equivFin (D x)).symm ((finProdFinEquiv.symm j).2))
  let rowEq (x : X) (j : Fin (total x)) :=
    (Q x *ᵥ flat (T x)) (coord x j) = flat (T x) (coord x j)
  have rows : Tests (atIndex enc total) (fun z => rowEq z.1 z.2) := by
    let r : (Σ x,Fin (total x)) → X := Sigma.fst
    let idx : ∀ z,Fin (total (r z)) := Sigma.snd
    have base : Computes (atIndex enc total) (fun z => enc (r z)) := Builds.base _ _
    have number : Counts (atIndex enc total) (fun z => (idx z).val) := Unary.index _ _
    have c₁ : Counts (atIndex enc total)
        (fun z => (Fintype.equivFin _ ((coord (r z) (idx z)).1)).val) := by
      simp only [coord,Equiv.apply_symm_apply]
      exact number.div (width.read r base)
    have c₂ : Counts (atIndex enc total)
        (fun z => (Fintype.equivFin _ ((coord (r z) (idx z)).2)).val) := by
      simp only [coord,Equiv.apply_symm_apply]
      exact number.mod (width.read r base)
    have sum : (e.pull r).Val (atIndex enc total) (fun z =>
        (Q (r z) *ᵥ flat (T (r z))) (coord (r z) (idx z))) := by
      refine ((ops.read r base).sumFin (hn.read r base) (f := fun z j =>
        Q (r z) (coord (r z) (idx z)) (coord (r z) j) *
          flat (T (r z)) (coord (r z) j)) ?_).cong ?_
      · intro Y code t j ht hj
        have k₁ : Counts code
            (fun y => (Fintype.equivFin _ ((coord (r (t y)) (j y)).1)).val) := by
          simp only [coord,Equiv.apply_symm_apply]
          exact hj.div (width.read (r ∘ t) (base.read t ht))
        have k₂ : Counts code
            (fun y => (Fintype.equivFin _ ((coord (r (t y)) (j y)).2)).val) := by
          simp only [coord,Equiv.apply_symm_apply]
          exact hj.mod (width.read (r ∘ t) (base.read t ht))
        exact (ops.read (r ∘ t) (base.read t ht)).mul
          (readQ (r ∘ t) (fun y => (coord (r (t y)) (idx (t y))).1)
            (fun y => (coord (r (t y)) (idx (t y))).2)
            (fun y => (coord (r (t y)) (j y)).1) (fun y => (coord (r (t y)) (j y)).2)
            (base.read t ht) (c₁.read t ht) (c₂.read t ht) k₁ k₂)
          (readT (r ∘ t) (fun y => (coord (r (t y)) (j y)).1)
            (fun y => (coord (r (t y)) (j y)).2) (base.read t ht) k₁ k₂)
      · intro z
        unfold Matrix.mulVec dotProduct
        let a := (Fintype.equivFin (D (r z))).prodCongr (Fintype.equivFin (D (r z)))
        let b := a.trans finProdFinEquiv
        exact b.symm.sum_comp (fun ij => Q (r z) (coord (r z) (idx z)) ij * flat (T (r z)) ij)
    exact sum.eq (readT r (fun z => (coord (r z) (idx z)).1)
      (fun z => (coord (r z) (idx z)).2) base c₁ c₂)
  have result := Known.allFin rowEq hn rows
  exact result.iff fun x => by
    constructor
    · intro h
      funext ij
      let number := finProdFinEquiv ((Fintype.equivFin (D x) ij.1),(Fintype.equivFin (D x) ij.2))
      simpa only [rowEq,coord,number,Equiv.symm_apply_apply] using h number
    · intro h j
      exact congrFun h (coord x j)

end Holant.Oracle.Chart.Weyl

namespace Holant.Oracle.Chart.MatRead
open Encoding

variable {X A B : Type} {enc : X → Word} {K : X → Type} {e : Index K}
  {M : ∀ x,Matrix A B (K x)}

theorem selected (h : MatRead enc e M) {i : X → A} {j : X → B}
    (hi : Tests enc i) (hj : Tests enc j) :
    e.Val enc (fun x => M x (i x) (j x)) :=
  (hi.map₂ hj Prod.mk).branch (fun p x => unary ((e.slot x) (M x p.1 p.2)).val)
    (fun p => h p.1 p.2)

end Holant.Oracle.Chart.MatRead

namespace Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads
open Matrix Oracle Oracle.Book Oracle.Chart Oracle.Propagation
open scoped Classical

variable {X D : Type} [Fintype D] {enc : X → Word} {S : X → Data D}
  {K : X → Type} [∀ x,Field (K x)] {e : Oracle.Index K} {a w : ℕ}
  {Gx : ∀ x,PhysicalLayout (S x) a}
  (P : HeadPacketReads enc e Gx w) (layout : Reads enc Gx)

include layout in
/-- Read an entry of the packet directly at four varying local indices. -/
theorem line_entry {Y : Type} {code : Y → Word} (r : Y → X)
    (i : ∀ y,Fin (Gx (r y)).regBook.entries.length)
    (j : ∀ y,Fin (P.count (r y) ((Gx (r y)).registeredPlace (i y))))
    (u v s t : ∀ y,Fin ((Gx (r y)).regDegree (i y)))
    (hr : Computes code (fun y => enc (r y)))
    (hi : Counts code (fun y => (i y).val)) (hj : Counts code (fun y => (j y).val))
    (hu : Counts code (fun y => (Fintype.equivFin _ (u y)).val))
    (hv : Counts code (fun y => (Fintype.equivFin _ (v y)).val))
    (hs : Counts code (fun y => (Fintype.equivFin _ (s y)).val))
    (ht : Counts code (fun y => (Fintype.equivFin _ (t y)).val)) :
    (e.pull r).Val code (fun y => P.line (r y) (i y) (j y) (u y,v y) (s y,t y)) := by
  let bound (y : Y) : Fintype.card (Fin ((Gx (r y)).regDegree (i y))) ≤ w := by
    simpa only [Fintype.card_fin] using P.width (r y) (i y)
  let cellAt (z : ∀ y,Fin ((Gx (r y)).regDegree (i y))) (y : Y) := cell (bound y) (z y)
  have known (z : ∀ y,Fin ((Gx (r y)).regDegree (i y)))
      (hz : Counts code (fun y => (Fintype.equivFin _ (z y)).val)) :
      Tests code (cellAt z) :=
    (hz.limited (a := w) (fun y => (Fintype.equivFin _ (z y)).isLt.le.trans (bound y))).determines
      (fun _ _ eq => Fin.ext eq)
  have packet := P.readLine r i j hr (layout.registeredPlaceRead r i hr hi) hj
  have result := packet.selected ((known u hu).map₂ (known v hv) Prod.mk)
    ((known s hs).map₂ (known t ht) Prod.mk)
  exact result.cong fun y => by
    simpa only [pack_apply,embed_cell,pairPos,cellAt] using
      (embed_cell (bound y) (P.line (r y) (i y) (j y)) (u y,v y) (s y,t y))

variable {L : X → Type} [∀ x,Field (L x)] [∀ x,Algebra (K x) (L x)] {f : Oracle.Index L}

include layout in
theorem line_entry_extension (extension : Extension.Indexed enc e f)
    {Y : Type} {code : Y → Word} (r : Y → X)
    (i : ∀ y,Fin (Gx (r y)).regBook.entries.length)
    (j : ∀ y,Fin (P.count (r y) ((Gx (r y)).registeredPlace (i y))))
    (u v s t : ∀ y,Fin ((Gx (r y)).regDegree (i y)))
    (hr : Computes code (fun y => enc (r y)))
    (hi : Counts code (fun y => (i y).val)) (hj : Counts code (fun y => (j y).val))
    (hu : Counts code (fun y => (Fintype.equivFin _ (u y)).val))
    (hv : Counts code (fun y => (Fintype.equivFin _ (v y)).val))
    (hs : Counts code (fun y => (Fintype.equivFin _ (s y)).val))
    (ht : Counts code (fun y => (Fintype.equivFin _ (t y)).val)) :
    (f.pull r).Val code (fun y => algebraMap (K (r y)) (L (r y))
      (P.line (r y) (i y) (j y) (u y,v y) (s y,t y))) :=
  extension.embed r _ hr (P.line_entry layout r i j u v s t hr hi hj hu hv hs ht)

end Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads
