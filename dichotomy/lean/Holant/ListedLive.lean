import Holant.ListedResult
import Holant.PackedContraction

/-! The product tensor is zero exactly when one local table is zero. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
open Oracle Oracle.Book Physical
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

namespace Data
variable (d : Data D)

def live := Physical.pack d.pin d.table ≠ 0

omit [Fintype D] [DecidableEq D] [Nonempty D] in
theorem live_iff :
    d.live ↔ ∀ v, ∃ t, d.table v t ≠ 0 := by
  constructor
  · intro h v
    obtain ⟨x,hx⟩ := Function.ne_iff.mp h
    exact ⟨_,(Finset.prod_ne_zero_iff.mp hx v (Finset.mem_univ _))⟩
  intro h
  choose t ht using h
  obtain ⟨x,hx⟩ := (Physical.layout d.pin D).surjective t
  intro e
  have k : Physical.pack d.pin d.table x ≠ 0 := by
    rw [Physical.pack,hx]
    exact Finset.prod_ne_zero_iff.mpr (fun v _ => ht v)
  exact k (congrFun e _)

def value := Packed.contract (Physical.pack d.pin d.table)

omit [DecidableEq D] [Nonempty D] in
theorem dead (h : ¬d.live) : d.value = 0 := by
  unfold live at h
  rw [value,not_not.mp h]
  simp [Packed.contract]

variable {X Y : Type} {enc : X → Word} {code : Y → Word} {S : X → Data D}
  {v : ∀ x, (S x).W} {i : ∀ x, (S x).I (v x)}
  {e : ∀ x, (S x).C × D}

variable (h : InputData enc S)
include h

omit [DecidableEq D] [Nonempty D] in
theorem InputData.live : Tests enc (fun x => (S x).live) := by
  simp only [live_iff]
  apply Book.all h.nodes
  intro Y code r v hr hv
  apply Book.any ((h.again r hr).labels_list hv)
  intro Z c q t hq ht
  have m := hr.read q hq
  exact ((h.entries (r ∘ q) _ _ m (hv.read q hq) ht).eq (h.ops.zero.read _ m)).not

omit [DecidableEq D] [Nonempty D] in
theorem InputData.live_value
    (k : ((order S).pull Subtype.val).Val (fun y : {x // (S x).live} => enc y.val)
      (fun y => (S y.val).value)) :
    (order S).Val enc (fun x => (S x).value) := by
  apply Oracle.Index.Item.cases _ h.live k
  exact (h.ops.zero.read Subtype.val (.identity _)).cong (fun y =>
    ((S y.val).dead y.property).symm)

end Data
end Holant.Channel.Filtration
