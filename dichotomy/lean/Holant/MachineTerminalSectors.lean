import Holant.MachineTerminalProjectorPhysical
import Holant.MachineCutMany

/-! Resolve sector labels of the terminal numerical pages in a bounded
extension. The returned projectors have exact geometric names up to the
computed enumeration, including padding and transpose at an opposite end. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace Holant.Oracle.Chart.Transfer
open Matrix Channel Descent Pauli
open scoped Kronecker

variable {X Y J K Ω : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [Field K] [Field Ω] {π : Place Ω} {ρ : K →+* Ω} {a : BasisMap X Y Ω}

omit [Fintype X] [DecidableEq X] in
theorem Along.copy {E : J → Channel.Op X} {R : J → Matrix X X Ω}
    (h : ∀ j, Along π (E j) (R j)) : Along π (Cut.copy E) (Cut.copy R) := by
  apply Along.sum
  intro j
  obtain ⟨L,he,hr⟩ := h j
  exact ⟨L ⊗ₖ L,by rw [pair_map,he],by rw [pair_map,hr]⟩

theorem BasisMap.Holds.read_sector_copy {E : J → Channel.Op X} {R : J → Matrix X X Ω}
    {M : Matrix (Y × Y) (Y × Y) K} (h : (a.pair a).Holds π ρ (Cut.copy E) M)
    (hR : ∀ j, Along π (E j) (R j)) : M.map ρ = Cut.copy (fun j => a.push (R j)) := by
  obtain ⟨S,hS,hs⟩ := h
  rw [hs,Images.same_value hS (Along.copy hR),BasisMap.push_copy]

section Machine
variable {U : Type} {enc : U → Word} {k L Ω' : U → Type} {e : Index k} {ext : Index L}
  [∀ x, Field (k x)] [∀ x, Field (L x)] [∀ x, Field (Ω' x)]
  [∀ x, Fintype (k x)] [∀ x, Fintype (L x)]
  [∀ x, Algebra (k x) (L x)] [∀ x, Algebra (k x) (Ω' x)]
  {B : U → Type} [∀ x, Fintype (B x)] {n m : ℕ} {p : U → ℕ} [∀ x, CharP (Ω' x) (p x)]
  {π : ∀ x, Place (Ω' x)} {a : ∀ x, BasisMap X Y (Ω' x)}
  {E : ∀ x, B x → Channel.Op X} {q : ∀ x, Page n Y (k x)}

theorem Page.sectors_from_copy (g : Extension.Indexed enc e ext) (θ : ∀ x, L x →ₐ[k x] Ω' x)
    (hsize : ∀ x, Fintype.card (B x) ≤ m) (hdeg : ∀ x, m.factorial ∣ Module.finrank (k x) (L x))
    (hchar : ∀ x, Fintype.card X < p x) (hE : ∀ x, Conditional.Sectors (E x))
    (read : Tape enc (Page.name e) q)
    (covers : ∀ x, ((a x).pair (a x)).Holds (π x) (algebraMap (k x) (Ω' x))
      (Cut.copy (E x)) (q x).copy)
    (lifts : ∀ x j, ∃ R, Along (π x) (E x j) R) :
    ∃ P : ∀ x, Fin m → Matrix Y Y (L x), (∀ i, MatRead enc ext (fun x => P x i)) ∧
      ∀ x, Cut.Padded (P x) ∧ ∃ tags : Cut.Used (P x) ≃ B x, ∀ i : Cut.Used (P x),
        (a x).Holds (π x) (θ x).toRingHom (E x (tags i)) (P x i.val) := by
  choose R hR using lifts
  have hcut (x : U) : Cut (R x) := by
    have hx (j : B x) := hR x j
    choose T hT t using hx
    rw [← show (fun j => (T j).map (π x).reduce) = R x from funext t]
    exact Images.reduce_cut (π x).A.subtype (π x).reduce Subtype.val_injective (hchar x)
      (by
        change Conditional.Sectors (fun j => (T j).map (π x).A.subtype)
        rw [show (fun j => (T j).map (π x).A.subtype) = E x from funext hT]
        exact hE x)
  obtain ⟨P,readP,hP⟩ := Cut.many g θ hsize hdeg
    (Page.read_copy read) (fun x => (a x).push_cut (hcut x))
    (fun x => (covers x).read_sector_copy (hR x))
  refine ⟨P,readP,fun x => ?_⟩
  obtain ⟨pad,tags,ht⟩ := hP x
  exact ⟨pad,tags,fun i => ⟨R x (tags i),hR x (tags i),ht i⟩⟩

theorem Page.read_named_projectors (g : Extension.Indexed enc e ext)
    (θ : ∀ x, L x →ₐ[k x] Ω' x)
    {G : ∀ x, Slot.Grid (E x)} (slot : ∀ x, (G x).I → Fin n)
    (hsize : ∀ x, Fintype.card (B x) ≤ m) (hdeg : ∀ x, m.factorial ∣ Module.finrank (k x) (L x))
    (hchar : ∀ x, Fintype.card X < p x) (hE : ∀ x, Conditional.Sectors (E x))
    (read : Tape enc (Page.name e) q)
    (covers : ∀ x, ((a x).pair (a x)).Holds (π x) (algebraMap (k x) (Ω' x))
      ((G x).gate ∅) (q x).copy)
    (cells : ∀ x i, ((a x).pair (a x)).Holds (π x) (algebraMap (k x) (Ω' x))
      ((G x).gate {i}) ((q x).cell (slot x i)))
    (lifts : ∀ x j, ∃ R, Along (π x) (E x j) R)
    (hm : ∀ x (j : B x) (i : (G x).I), (Fintype.card (Slot.rest ((G x).T j) i) : Ω' x) ≠ 0)
    (hn : ∀ x (j : B x) (i : (G x).I), (Fintype.card ((G x).T j i × (G x).T j i) : Ω' x) ≠ 0) :
    ∃ (P : ∀ x, Fin m → Matrix Y Y (L x))
      (R : ∀ x, Fin m → Fin n → Matrix (Y × Y) (Y × Y) (L x)),
      (∀ j, MatRead enc ext (fun x => P x j)) ∧
      (∀ j i, MatRead enc ext (fun x => R x j i)) ∧
      ∀ x, ∃ tags : Cut.Used (P x) ≃ B x, ∀ (j : Cut.Used (P x)) i,
        ((a x).pair (a x).dual).Holds (π x) (θ x).toRingHom
          ((G x).matrixSector i (tags j)) (R x j.val (slot x i)) := by
  have hc (x : U) : ((a x).pair (a x)).Holds (π x) (algebraMap (k x) (Ω' x))
      (Cut.copy (E x)) (q x).copy := by
    simpa only [Slot.Grid.empty,Cut.copy,Register.control] using covers x
  obtain ⟨P,hP,hTags⟩ := Page.sectors_from_copy g θ hsize hdeg hchar hE read hc lifts
  let C (x : U) (i : Fin n) := ((q x).cell i).map (algebraMap (k x) (L x))
  have rC (i : Fin n) : MatRead enc ext (fun x => C x i) := fun a b =>
    g.embed id _ (.identity _) (Page.read_cell read (k := fun _ => i) (.const _ i.val) a b)
  refine ⟨P,fun x j i => slotProjector (P x j) (C x i),hP,
    fun j i => slotProjector_read g.field (hP j) (rC i),fun x => ?_⟩
  obtain ⟨_,tags,hTags⟩ := hTags x
  refine ⟨tags,fun j i => (G x).matrixSector_terminal i (tags j)
    (hE x) (hm x _ i) (hn x _ i) (hTags j) ?_⟩
  obtain ⟨T,hT,he⟩ := cells x i
  exact ⟨T,hT,(Matrix.ext fun a b => (θ x).commutes _).trans he⟩

end Machine
end Holant.Oracle.Chart.Transfer
