import Holant.ListedLive

/-! Splitting a contraction by the common sector of each edge. The number
of residual coordinates can vary with the sector, including empty sectors. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
open scoped Classical

namespace Packed

variable {C D K : Type} [Fintype C] [Fintype D] [Field K]
    {B : C → Type} [∀ e, Fintype (B e)]

def labelRow (label : ∀ e, D → B e) (x : C → D) : ∀ e, B e :=
  fun e => label e (x e)

def fibreRows (label : ∀ e, D → B e) (b : ∀ e, B e) :
    (∀ e, {u : D // label e u = b e}) ≃ {x : C → D // labelRow label x = b} where
  toFun x := ⟨fun e => (x e).val, funext fun e => (x e).property⟩
  invFun x e := ⟨x.val e, congrFun x.property e⟩
  left_inv _ := funext fun _ => Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

def fibreValue (label : ∀ e, D → B e) (f : Tensor K C D) (b : ∀ e, B e) : K :=
  ∑ y : ∀ e, {u : D // label e u = b e}, f (diagonal (fun e => (y e).val))

theorem contract_eq_sum_fibres (label : ∀ e, D → B e) (f : Tensor K C D) :
    contract f = ∑ b, fibreValue label f b := by
  unfold contract
  rw [← Fintype.sum_fiberwise (labelRow label)]
  exact Finset.sum_congr rfl fun b _ =>
    ((fibreRows label b).sum_comp (fun x => f (diagonal x.val))).symm

end Packed

namespace Data

variable {D : Type} [Fintype D] (d : Data D)

def sectorValue (b : d.C → D) : d.K :=
  ∑ y : ∀ e, Fiber.Slot d.K (d.label e) (b e),
    ∏ v, d.table v (fun i =>
      let e := Physical.edge d.pin v i
      Fiber.coord d.K (d.label e) (b e) (y e))

theorem fibreValue_eq_sectorValue (b : d.C → D) :
    Packed.fibreValue d.label (Physical.pack d.pin d.table) b = d.sectorValue b := by
  symm
  exact (Equiv.piCongrRight (fun e => (Fiber.rankIndex d.K (d.label e) (b e)).symm)).sum_comp
    (fun y : ∀ e, {u : D // d.label e u = b e} =>
      Packed.diagonal (fun e => (y e).val) |> Physical.pack d.pin d.table)

theorem value_eq_sum_sectors : d.value = ∑ b, d.sectorValue b := by
  unfold value
  rw [Packed.contract_eq_sum_fibres d.label]
  exact Finset.sum_congr rfl fun b _ => d.fibreValue_eq_sectorValue b

/-- A zero local block makes the entire fixed-choice fibre vanish. -/
theorem sectorValue_zero_at (b : d.C → D) (v : d.W)
    (h : ∀ y : Physical.Cell d.K d.pin d.label v (fun i => b (Physical.edge d.pin v i)),
      d.table v (Physical.word d.K d.pin d.label v (fun i => b (Physical.edge d.pin v i)) y) = 0) :
    d.sectorValue b = 0 := by
  unfold sectorValue
  apply Finset.sum_eq_zero
  intro y _
  exact Finset.prod_eq_zero (Finset.mem_univ v) (h fun i => y (Physical.edge d.pin v i))

end Data
end Holant.Channel.Filtration
