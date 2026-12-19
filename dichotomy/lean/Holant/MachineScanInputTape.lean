import Holant.MachineScanBootstrap
import Holant.MachineScanProbeCode

/-! Read a physical scan address and the incident page masks from the
same unmarked graph as the local tensor. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Channel.Filtration.Data
open Oracle Oracle.Book Oracle.Chart Oracle.Chart.Transfer Physical
open scoped Classical

def numberedPorts {D : Type} (S : Data D) (v : S.W) {a : ℕ}
    (eq : (S.pos v).entries.length = a) : Fin a ≃ S.I v :=
  (finCongr eq.symm).trans (S.pos v).order.symm

variable {X D : Type} [Fintype D] {enc : X → Word} {S : X → Data D}
  (h : InputData enc S) {v : ∀ x,(S x).W} {i : ∀ x,(S x).I (v x)}

include h in
theorem InputData.scan_port_numbered (hv : Read enc (fun x => (S x).nodes) v)
    {a : ℕ} (eq : ∀ x, ((S x).pos (v x)).entries.length = a) (j : Fin a) :
    Read enc (fun x => (S x).pos (v x)) (fun x => (S x).numberedPorts (v x) (eq x) j) :=
  Book.at_slot (h.pos id v (.identity _) hv) (fun x => finCongr (eq x).symm j) (.const _ j.val)

include h in
theorem InputData.scan_arity (hv : Read enc (fun x => (S x).nodes) v)
    {b : ℕ} (bound : ∀ x,Fintype.card ((S x).I (v x)) ≤ b) :
    let arity (x : X) : Fin (b+1) := ⟨((S x).pos (v x)).entries.length,
      (Book.length (fun y => (S y).pos (v y)) x).trans_le (bound x) |> Nat.lt_succ_of_le⟩
    Tests enc arity :=
  Unary.asFin (h.pos id v (.identity _) hv).count

include h in
private theorem scan_end_item {w : ∀ x,(S x).C} {b : X → Bool}
    (hw : Read enc (fun x => (S x).wires) w) (hb : Tests enc b) :
    (scanEnds S).Item false (fun _ => True) enc (fun x => (w x,b x)) := by
  apply (Index.pair_item (e := wireIndex S) (d := Index.fixed X Bool)
    (.const _ _) (fun x => (w x,b x))).mpr
  exact ⟨Book.listed h.wires hw,(Book.fixed_read hb).finite⟩

include h in
theorem InputData.scan_read_end (hv : Read enc (fun x => (S x).nodes) v)
    (hi : Read enc (fun x => (S x).pos (v x)) i) :
    (scanEnds S).Item false (fun _ => True) enc (fun x => (S x).pin ⟨v x,i x⟩) := by
  obtain ⟨hw,hb⟩ := h.pin id v i (.identity _) hv hi
  exact (scan_end_item h hw hb).cong (fun x => Prod.eta _)

omit [Fintype D] in
theorem InputData.scan_opposite {a : ∀ x,(S x).C × Bool}
    (ha : (scanEnds S).Item false (fun _ => True) enc a) :
    (scanEnds S).Item false (fun _ => True) enc (fun x => ((a x).1,!(a x).2)) := by
  obtain ⟨hw,hb⟩ := (Index.pair_item (e := wireIndex S) (d := Index.fixed X Bool) (.const _ _) a).mp ha
  apply (Index.pair_item (e := wireIndex S) (d := Index.fixed X Bool) (.const _ _)
    (fun x => ((a x).1,!(a x).2))).mpr
  have bit : Tests enc (fun x => (a x).2) := Known.finite (fun b =>
    (hb.ordinal.eq (.const _ (Fintype.equivFin Bool b).val)).iff (fun x => by
      change (Fintype.equivFin Bool (a x).2).val = (Fintype.equivFin Bool b).val ↔ (a x).2 = b
      exact Fin.ext_iff.symm.trans (Fintype.equivFin Bool).injective.eq_iff))
  exact ⟨hw,(Book.fixed_read (bit.map Bool.not)).finite⟩

include h in
theorem InputData.scan_read_address {a : ∀ x,(S x).C × Bool}
    (ha : (scanEnds S).Item false (fun _ => True) enc a) :
    Read enc (fun x => (S x).nodes) (fun x => ((S x).pin.symm (a x)).1) ∧
      Read enc (fun x => (S x).pos ((S x).pin.symm (a x)).1) (fun x => ((S x).pin.symm (a x)).2) := by
  obtain ⟨hw,hb⟩ := (Index.pair_item (e := wireIndex S) (d := Index.fixed X Bool) (.const _ _) a).mp ha
  have wire : Read enc (fun x => (S x).wires) (fun x => (a x).1) := by
    refine (Book.at_slot h.wires (fun x => (wireIndex S).slot x (a x).1) hw.ordinal).cong ?_
    intro x
    exact ((S x).wires.order.symm_apply_apply (a x).1)
  have bit : Tests enc (fun x => (a x).2) := Known.finite (fun b =>
    (hb.ordinal.eq (.const _ (Fintype.equivFin Bool b).val)).iff (fun x => by
      change (Fintype.equivFin Bool (a x).2).val = (Fintype.equivFin Bool b).val ↔ (a x).2 = b
      exact Fin.ext_iff.symm.trans (Fintype.equivFin Bool).injective.eq_iff))
  have probe := h.readEnd wire bit
  exact ⟨Book.first probe,Book.second probe⟩

variable {d : ℕ} {q : ∀ x, ((S x).C × Bool) → Page d D (S x).K}

include h in
theorem InputData.scan_page_at (hq : Tape enc (Page.stateName (scanEnds S) (order S)) q)
    (hv : Read enc (fun x => (S x).nodes) v) (hi : Read enc (fun x => (S x).pos (v x)) i) :
    Tape enc (Page.name (order S)) (fun x => q x ((S x).pin ⟨v x,i x⟩)) :=
  Page.state_entry hq (h.scan_read_end hv hi)

include h in
theorem InputData.scan_vertex_mask {I : Type} [Fintype I] (hq : Tape enc (Page.stateName (scanEnds S) (order S)) q)
    (hv : Read enc (fun x => (S x).nodes) v) (num : ∀ x,I ≃ (S x).I (v x))
    (port : ∀ i, Read enc (fun x => (S x).pos (v x)) (fun x => num x i))
    (mask : I → List (Fin d)) :
    MatRead enc (order S) (fun x =>
      BasisMap.vertexGate (fun i => (q x ((S x).pin ⟨v x,num x i⟩)).mask (mask i))) :=
  Page.read_vertexMask h.ops (fun i => h.scan_page_at hq hv (port i)) mask

include h in
theorem InputData.scan_vertex_ket {I : Type} [Fintype I] [Nonempty I]
    (hv : Read enc (fun x => (S x).nodes) v) (num : ∀ x,I ≃ (S x).I (v x))
    (port : ∀ i, Read enc (fun x => (S x).pos (v x)) (fun x => num x i))
    (a : I → D) : (order S).Val enc (fun x => (S x).table (v x) (a ∘ (num x).symm)) := by
  have pos := h.pos id v (.identity _) hv
  apply h.entries id v _ (.identity _) hv
  apply Book.tabulate pos
  intro Y code r j hr hj
  have key : Tests code (fun y => (num (r y)).symm (j y)) := by
    apply Known.finite
    intro k
    exact (Book.eq hj ((port k).read r hr)).iff (fun y => (Equiv.symm_apply_eq _).symm)
  exact Book.fixed_read (key.map a)

end Holant.Channel.Filtration.Data
