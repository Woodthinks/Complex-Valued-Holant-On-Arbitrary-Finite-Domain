import Holant.MachineRegisteredPacketAccess
import Holant.ScalarCoverRegisteredOrder
import Holant.ScalarCoverRegisteredNumbering

/-! The increasing order of kept axes agrees with the physical register
book. Its compact addresses and its carrier sizes therefore refer to the
same original wire and slot, including when the register is empty. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Data.PhysicalLayout
open Oracle Oracle.Tour
open scoped Classical

private theorem strictMono_eq_of_image {n m : ℕ} (p q : Fin n → Fin m)
    (hp : StrictMono p) (hq : StrictMono q)
    (same : ∀ k,k ∈ Set.range p ↔ k ∈ Set.range q) : p = q := by
  by_contra ne
  let bad := Finset.univ.filter (fun i => p i ≠ q i)
  have existsBad : bad.Nonempty := by
    by_contra none
    apply ne
    funext i
    by_contra hi
    exact none ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let i := bad.min' existsBad
  have fail : p i ≠ q i := (Finset.mem_filter.mp (bad.min'_mem existsBad)).2
  have earlier (j : Fin n) (h : j < i) : p j = q j := by
    by_contra hj
    exact h.not_ge (bad.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))
  rcases lt_or_gt_of_ne fail with h|h
  · obtain ⟨j,hj⟩ := (same _).mp ⟨i,rfl⟩
    have lt : j < i := hq.lt_iff_lt.mp (hj.trans_lt h)
    exact lt.ne (hp.injective ((earlier j lt).trans hj))
  · obtain ⟨j,hj⟩ := (same _).mpr ⟨i,rfl⟩
    have lt : j < i := hp.lt_iff_lt.mp (hj.trans_lt h)
    exact lt.ne (hq.injective ((earlier j lt).symm.trans hj))

variable {D : Type} {s : Data D} {a : ℕ} (G : PhysicalLayout s a)

private theorem regBook_strict :
    StrictMono (fun i => (G.regBook.order.symm i).val) := by
  have ordered : (Book.fin (s.formalSize a)).entries.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj h
    simpa [Book.fin,Book.ofEquiv,Fin.lt_def] using h
  have entries : (G.regBook.entries.map Subtype.val).Pairwise (· < ·) := by
    change (G.regBook.entries.map (fun i => id i.val)).Pairwise (· < ·)
    simp only [regBook,Book.subset,List.attachWith_map_val,List.map_id_fun]
    exact ordered.filter _
  have pairs := List.pairwise_map.mp entries
  intro i j h
  exact List.pairwise_iff_get.mp pairs i j h

variable {X : Type} [Fintype X] (e : X ↪ Fin (s.formalSize a))
  (support : ∀ i,i ∈ Set.range e ↔ G.retained i)

include support in
theorem regBook_count : Fintype.card X = G.regBook.entries.length := by
  let g : X → G.Reg := fun x => ⟨e x,(support _).mp ⟨x,rfl⟩⟩
  have bijective : Function.Bijective g := by
    constructor
    · exact fun _ _ h => e.injective (congrArg Subtype.val h)
    · rintro ⟨i,hi⟩
      obtain ⟨x,hx⟩ := (support i).mpr hi
      exact ⟨x,Subtype.ext hx⟩
  exact (Fintype.card_congr ((Equiv.ofBijective g bijective).trans G.regBook.order)).trans
    (Fintype.card_fin _)

include support in
theorem regBook_number (same : Fintype.card X = G.regBook.entries.length) (x : X) :
    (G.regBook.order.symm (finCongr same (numberingOfEmbedding e x))).val = e x := by
  let r : Fin (Fintype.card X) → Fin (s.formalSize a) :=
    fun i => (G.regBook.order.symm (finCongr same i)).val
  have strict : StrictMono r := by
    intro i j h
    exact G.regBook_strict (show finCongr same i < finCongr same j from h)
  have image (i : Fin (s.formalSize a)) : i ∈ Set.range (orderedImage e) ↔ i ∈ Set.range r := by
    constructor
    · rintro ⟨j,rfl⟩
      obtain ⟨y,rfl⟩ := (numberingOfEmbedding e).surjective j
      rw [orderedImage_numbering]
      let k : G.Reg := ⟨e y,(support _).mp ⟨y,rfl⟩⟩
      refine ⟨(finCongr same).symm (G.regBook.order k),?_⟩
      change (G.regBook.order.symm (finCongr same _)).val = _
      rw [Equiv.apply_symm_apply,Equiv.symm_apply_apply]
    · rintro ⟨j,rfl⟩
      obtain ⟨y,hy⟩ := (support _).mpr (G.regBook.order.symm (finCongr same j)).property
      exact ⟨numberingOfEmbedding e y,(orderedImage_numbering e y).trans hy⟩
  have ordered := strictMono_eq_of_image (orderedImage e) r (orderedImage e).strictMono strict image
  exact (congrFun ordered.symm (numberingOfEmbedding e x)).trans (orderedImage_numbering e x)

include support in
theorem registeredPlaceCast_ordered (same : Fintype.card X = G.regBook.entries.length) (x : X) :
    G.registeredPlaceCast same (numberingOfEmbedding e x) = formalPlaceEquiv s a (e x) :=
  congrArg (formalPlaceEquiv s a) (G.regBook_number e support same x)

include support in
theorem regDegree_ordered (same : Fintype.card X = G.regBook.entries.length) (x : X) :
    G.regDegree (finCongr same (numberingOfEmbedding e x)) = G.degree (e x) :=
  congrArg G.degree (G.regBook_number e support same x)

end Holant.Channel.Filtration.Data.PhysicalLayout

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Channel Channel.Filtration Cook.Directed Change Slot.Array Many.Local Oracle.Tour
open Channel.Filtration.Physical (Input)
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v,I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed)
  {Ω : Type} [Fintype Ω] {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v,Occupied W f v)
  {s : Data D} {a : ℕ} (layout : Data.PhysicalLayout s a)
  (formal : AxisWire (W:=W) (pin:=pin) (Ω:=Ω) ↪ Fin (s.formalSize a))
  (support : ∀ i,i ∈ Set.range (B.formalRetained edge x formal) ↔ layout.retained i)

include support in
theorem orderedRetained_count :
    Fintype.card (B.KeptWire edge x) = layout.regBook.entries.length :=
  layout.regBook_count (B.formalRetained edge x formal) support

include support in
theorem orderedRetained_place
    (same : Fintype.card (B.KeptWire edge x) = layout.regBook.entries.length)
    (w : B.KeptWire edge x) :
    layout.registeredPlaceCast same (B.orderedRetainedNumber edge x formal w) =
      Data.PhysicalLayout.formalPlaceEquiv s a (formal w.val) :=
  layout.registeredPlaceCast_ordered (B.formalRetained edge x formal) support same w

include support in
theorem orderedRetained_degree
    (degree : ∀ w : B.KeptWire edge x,Fintype.card (B.axisCarrier x w.val) = layout.degree (formal w.val))
    (same : Fintype.card (B.KeptWire edge x) = layout.regBook.entries.length)
    (i : Fin (Fintype.card (B.KeptWire edge x))) :
    Fintype.card (B.numberedRetainedCarrier edge x (B.orderedRetainedNumber edge x formal) i) =
      layout.regDegree (finCongr same i) := by
  let idx := B.orderedRetainedNumber edge x formal
  have order : layout.regDegree (finCongr same (idx (idx.symm i))) = layout.degree (formal (idx.symm i).val) :=
    layout.regDegree_ordered (B.formalRetained edge x formal) support same (idx.symm i)
  rw [Equiv.apply_symm_apply] at order
  exact (degree (idx.symm i)).trans order.symm

end Holant.Pauli.Sites.Selection.Plan.Viewed
