import Holant.MachineActiveImage
import Holant.MachineScanSchedule
import Holant.MachineScanMaskCode

/-! Build the initial page table directly from the computed closed input
tables. Each physical end starts with one slot on its paired active image. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Data
open Oracle Oracle.Book Oracle.Chart Oracle.Chart.Transfer Physical Matrix
open scoped Classical Kronecker

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {enc : X → Word} {S : X → Data D}

def wireIndex (S : X → Data D) : Oracle.Index (fun x => (S x).C) :=
  ⟨fun x => (S x).wires.entries.length,fun x => (S x).wires.order⟩

def scanEnds (S : X → Data D) : Oracle.Index (fun x => (S x).C × Bool) :=
  (wireIndex S).pair (Index.fixed X Bool)

omit [DecidableEq D] [Nonempty D] in
theorem InputData.scanEnds_clock (h : InputData enc S) : (scanEnds S).Clock false (fun _ => True) enc :=
  Index.pair_clock (e := wireIndex S) h.wires.count (.const _ _)

theorem InputData.scan_initial_paired (h : InputData enc S) (d : ℕ)
    (live : ∀ x, (S x).live) (closed : ∀ x, Packed.Closed (Physical.pack (S x).pin (S x).table)) :
    ∃ P : ∀ x, ((S x).C × Bool) → Matrix D D (S x).K,
      Tape enc (Page.stateName (scanEnds S) (order S)) (fun x a => Page.whole (d := d) (P x a ⊗ₖ P x a)) ∧
      ∀ x a, let u := (S x).pin.symm a
        let v := (S x).pin.symm (a.1,!a.2)
        Oracle.Chart.Images.Range (localFlatten (S x).table u.1 u.2) (P x a) ∧
          Oracle.Chart.Images.Range (localFlatten (S x).table v.1 v.2) (P x a)ᵀ := by
  let p := scanEnds S
  let Y := Σ x : X, (S x).C × Bool
  let initialCode := p.inspect enc
  let origin : Y → X := Sigma.fst
  have read : Computes initialCode (fun z : Y => enc (origin z)) := p.origin
  have clock : ((Index.fixed X Bool).pull origin).Clock false (fun _ => True) initialCode := .const _ _
  have pairCode : ((wireIndex S).pull origin |>.pair ((Index.fixed X Bool).pull origin)).Item
      false (fun _ => True) initialCode (fun z : Y => z.2) := p.element
  obtain ⟨wireCode,bitCode⟩ := (Index.pair_item clock (fun z : Y => z.2)).mp pairCode
  have wires := h.wires.read origin read
  have wire : Read initialCode (fun z => (S (origin z)).wires) (fun z => z.2.1) := by
    refine (Book.at_slot wires (fun z => (wireIndex S).slot (origin z) z.2.1) wireCode).cong ?_
    intro z
    exact ((S (origin z)).wires.order.symm_apply_apply _)
  have side : Tests initialCode (fun z : Y => z.2.2) := Known.finite (fun b =>
    (bitCode.ordinal.eq (.const _ (Fintype.equivFin Bool b).val)).iff (fun z => by
      change (Fintype.equivFin Bool z.2.2).val = (Fintype.equivFin Bool b).val ↔ z.2.2 = b
      exact Fin.ext_iff.symm.trans (Fintype.equivFin Bool).injective.eq_iff))
  obtain ⟨out,readout,hout⟩ := (h.read origin read).activeProjection (b := fun z : Y => z.2.2)
    wire side (fun z => live (origin z)) (fun z => closed (origin z))
  let P (x : X) (a : (S x).C × Bool) := out ⟨x,a⟩
  refine ⟨P,Page.state_encode h.scanEnds_clock ?_,fun x a => hout ⟨x,a⟩⟩
  exact Page.write_whole (MatRead.pair (h.ops.read origin read) readout readout)

theorem InputData.scan_initial (h : InputData enc S) (d : ℕ)
    (live : ∀ x, (S x).live) (closed : ∀ x, Packed.Closed (Physical.pack (S x).pin (S x).table)) :
    ∃ P : ∀ x, ((S x).C × Bool) → Matrix D D (S x).K,
      Tape enc (Page.stateName (scanEnds S) (order S)) (fun x a => Page.whole (d := d) (P x a ⊗ₖ P x a)) ∧
      ∀ x a, let u := (S x).pin.symm a
        Oracle.Chart.Images.Range (localFlatten (S x).table u.1 u.2) (P x a) := by
  obtain ⟨P,tape,paired⟩ := h.scan_initial_paired d live closed
  exact ⟨P,tape,fun x a => (paired x a).1⟩

theorem InputData.scan_active_at (h : InputData enc S)
    (live : ∀ x, (S x).live) (closed : ∀ x, Packed.Closed (Physical.pack (S x).pin (S x).table))
    {P : ∀ x, ((S x).C × Bool) → Matrix D D (S x).K}
    (paired : ∀ x a, let u := (S x).pin.symm a
      let v := (S x).pin.symm (a.1,!a.2)
      Oracle.Chart.Images.Range (localFlatten (S x).table u.1 u.2) (P x a) ∧
        Oracle.Chart.Images.Range (localFlatten (S x).table v.1 v.2) (P x a)ᵀ)
    {v : ∀ x,(S x).W} {i : ∀ x,(S x).I (v x)}
    (hv : Read enc (fun x => (S x).nodes) v) (hi : Read enc (fun x => (S x).pos (v x)) i) :
    MatRead enc (order S) (fun x => P x ((S x).pin ⟨v x,i x⟩)) := by
  obtain ⟨he,hb⟩ := h.pin id v i (.identity _) hv hi
  obtain ⟨R,hR,hpair⟩ := h.activeProjection he hb live closed
  refine fun u w => (hR u w).cong fun x => congrFun (congrFun ?_ u) w
  let a := (S x).pin ⟨v x,i x⟩
  change R x = P x a
  exact Images.align_unique (paired x a).1 (paired x a).2 ⟨(hpair x).1.spans,(hpair x).2.acts⟩

end Holant.Channel.Filtration.Data
