import Holant.PackedSectorSupport
import Holant.ChannelFlagFiber
import Holant.LocalPairedImage

/-! The paired projections computed in physical coordinates may be
restricted to any common edge sector that they preserve. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Fiber
open Matrix
open scoped Classical

variable {K D : Type} [Field K] [Fintype D] (p : D → D)

private theorem coord_of_label (b : D) {a : D} (h : p a = b) : a ∈ Set.range (coord K p b) := by
  obtain ⟨⟨c,j⟩,rfl⟩ := (number K p).symm.surjective a
  change p (coord K p c j) = b at h
  rw [label K p c j] at h
  subst c
  exact ⟨j,rfl⟩

theorem gather_mulVec_coord (P : Array K p) (f : D → K) (b : D) (i : Slot K p b) :
    (gather p P *ᵥ f) (coord K p b i) = (P b *ᵥ (f ∘ coord K p b)) i := by
  change (∑ j, gather p P (coord K p b i) j * f j) = ∑ j, P b i j * f (coord K p b j)
  symm
  apply Fintype.sum_of_injective (coord K p b)
  · intro j k h
    exact eq_of_heq (Sigma.mk.inj_iff.mp ((number K p).symm.injective h)).2
  · intro j hj
    have hz : gather p P (coord K p b i) j = 0 := by
      by_contra hn
      have e := gather_stays p P _ _ hn
      rw [label K p b i] at e
      exact hj (coord_of_label p b e.symm)
    rw [hz,zero_mul]
  · intro j
    rw [gather_entry]

theorem gather_transpose (P : Array K p) : (gather p P)ᵀ = gather p (fun b => (P b)ᵀ) := by
  ext a b
  obtain ⟨⟨c,i⟩,rfl⟩ := (number K p).symm.surjective a
  obtain ⟨⟨e,j⟩,rfl⟩ := (number K p).symm.surjective b
  change gather p P (coord K p e j) (coord K p c i) =
    gather p (fun l => (P l)ᵀ) (coord K p c i) (coord K p e j)
  by_cases h : c = e
  · subst e
    rw [gather_entry,gather_entry]
    rfl
  · have he : p (coord K p c i) ≠ p (coord K p e j) := by simpa only [label] using h
    have h₁ : gather p P (coord K p e j) (coord K p c i) = 0 :=
      not_ne_iff.mp (mt (gather_stays p P _ _) (Ne.symm he))
    have h₂ : gather p (fun l => (P l)ᵀ) (coord K p c i) (coord K p e j) = 0 :=
      not_ne_iff.mp (mt (gather_stays p _ _ _) he)
    exact h₁.trans h₂.symm

end Holant.Channel.Filtration.Fiber

namespace Holant.Channel.Filtration.Data
open Matrix Physical
open scoped Classical

variable {D : Type} [Fintype D] (d : Data D) (b : d.C → D) {A : d.C → Type}
  [∀ e, Fintype (A e)]
  (U : ∀ e, Matrix (d.FibreSlot b e) (A e) d.K)
  (V : ∀ e, Matrix (A e) (d.FibreSlot b e) d.K)

private theorem sectorTable_update (v : d.W) (i : d.I v)
    (x : ∀ i : d.I v, d.FibreSlot b (edge d.pin v i)) (a : d.FibreSlot b (edge d.pin v i)) :
    d.sectorTable b v (Function.update x i a) = d.table v
      (Function.update (fun j => Fiber.coord d.K (d.label (edge d.pin v j)) (b (edge d.pin v j)) (x j)) i
        (Fiber.coord d.K (d.label (edge d.pin v i)) (b (edge d.pin v i)) a)) := by
  apply congrArg (d.table v)
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [Function.update_of_ne,h]

/-- Recover local support on a sector from the ambient flattening images
when the physical projection has the corresponding diagonal block. -/
theorem support_of_block_projection
    (P : ∀ e, Fiber.Array d.K (d.label e))
    (entries : ∀ e, P e (b e) = U e * V e)
    (fixed : ∀ v i (z : d.I v → D),
      (if dual d.pin v i then (Fiber.gather (d.label (edge d.pin v i)) (P (edge d.pin v i)))ᵀ
       else Fiber.gather (d.label (edge d.pin v i)) (P (edge d.pin v i))) *ᵥ
        (fun a => d.table v (Function.update z i a)) = (fun a => d.table v (Function.update z i a))) :
    ∀ v i x, (fun a => d.sectorTable b v (Function.update x i a)) ∈
      (d.readFrame b U V v i).mulVecLin.range := by
  intro v i x
  let e := edge d.pin v i
  let z (j : d.I v) := Fiber.coord d.K (d.label (edge d.pin v j)) (b (edge d.pin v j)) (x j)
  let f (a : d.FibreSlot b e) := d.sectorTable b v (Function.update x i a)
  refine ⟨d.writeFrame b U V v i *ᵥ f,?_⟩
  change d.readFrame b U V v i *ᵥ (d.writeFrame b U V v i *ᵥ f) = f
  rw [Matrix.mulVec_mulVec]
  funext a
  have h := congrFun (fixed v i z) (Fiber.coord d.K (d.label e) (b e) a)
  have hf : (fun a₀ => d.table v (Function.update z i a₀)) ∘ Fiber.coord d.K (d.label e) (b e) = f :=
    funext fun a₀ => (d.sectorTable_update b v i x a₀).symm
  by_cases side : dual d.pin v i = true
  · rw [ite_eq_left side,Fiber.gather_transpose,Fiber.gather_mulVec_coord,hf,entries] at h
    simpa only [readFrame,writeFrame,ite_eq_left side,Matrix.transpose_mul] using h.trans (congrFun hf a)
  · rw [ite_eq_right side,Fiber.gather_mulVec_coord,hf,entries] at h
    simpa only [readFrame,writeFrame,ite_eq_right side] using h.trans (congrFun hf a)

/-- The mode support needed by fibre extraction follows from the same
flattening range certificates produced by the active projection scan. -/
theorem support_of_flatten_projection
    (P : ∀ e, Fiber.Array d.K (d.label e))
    (entries : ∀ e, P e (b e) = U e * V e)
    (projection : ∀ v i, Oracle.Chart.Images.Range (localFlatten d.table v i)
      (if dual d.pin v i then (Fiber.gather (d.label (edge d.pin v i)) (P (edge d.pin v i)))ᵀ
       else Fiber.gather (d.label (edge d.pin v i)) (P (edge d.pin v i)))) :
    ∀ v i x, (fun a => d.sectorTable b v (Function.update x i a)) ∈
      (d.readFrame b U V v i).mulVecLin.range := by
  apply d.support_of_block_projection b U V P entries
  intro v i z
  exact congrArg (fun F : Matrix D (d.I v → D) d.K => F.col z) (projection v i).acts

end Holant.Channel.Filtration.Data
