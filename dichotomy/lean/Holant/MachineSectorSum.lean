import Holant.PackedBlockSum
import Holant.MachineRouteSum
import Holant.MachineFieldExtension

/-! The two routed sweeps yield the original residue-field contraction when
their physical choices enumerate the edge sectors and the corresponding
blocks give their scalar values. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Routing

open Channel.Filtration ClassicalSum
open scoped Classical
attribute [local instance] tupleSort Holant.ClassicalSum.Family.tupleEq

variable {D X : Type} [Fintype D] {enc : X → Word} {S : X → Data D}
  {L : X → Type} [∀ x, Field (L x)] [∀ x, Fintype (L x)] [∀ x, DecidableEq (L x)]
  [∀ x, Algebra (S x).K (L x)]
  {e : Oracle.Index (fun x => (S x).K)} {f : Oracle.Index L}
  {w d b m : ℕ} {p : X → ℕ} [∀ x, CharP (L x) (p x)] {R : ∀ x, Routed w (L x) d b}

/-- The naming of physical choices only occurs in the proof. The machine
runs the two sweeps in the extension and decodes their scalar in the
ground field. -/
theorem Program.sectorValue (h : Program enc f R m) (g : Extension.Indexed enc e f)
    (hd : ∀ x, d < p x) (hw : ∀ x, w < p x) (hc : ∀ x, (R x).Good)
    (names : ∀ x, (R x).P.choice ≃ ((S x).C → D))
    (blocks : ∀ x a, Block.contraction ((R x).frame a) =
      algebraMap (S x).K (L x) ((S x).sectorValue (names x a))) :
    e.Val enc (fun x => (S x).value) := by
  apply g.down
  refine (h.sum g.field hd hw hc).cong ?_
  intro x
  rw [(S x).value_eq_sum_sectors, map_sum]
  exact Fintype.sum_equiv (names x) _ _ (blocks x)

/-- A recovered alphabet may omit labels that contribute zero. -/
theorem Program.sectorValue_on_support (h : Program enc f R m) (g : Extension.Indexed enc e f)
    (hd : ∀ x, d < p x) (hw : ∀ x, w < p x) (hc : ∀ x, (R x).Good)
    (names : ∀ x, (R x).P.choice ↪ ((S x).C → D))
    (blocks : ∀ x a, Block.contraction ((R x).frame a) =
      algebraMap (S x).K (L x) ((S x).sectorValue (names x a)))
    (outside : ∀ x b, b ∉ Set.range (names x) → (S x).sectorValue b = 0) :
    e.Val enc (fun x => (S x).value) := by
  apply g.down
  refine (h.sum g.field hd hw hc).cong ?_
  intro x
  rw [(S x).value_eq_sum_sectors,map_sum]
  simp only [Routed.scalar,blocks]
  let val (b : (S x).C → D) := algebraMap (S x).K (L x) ((S x).sectorValue b)
  have he (b : (S x).C → D) (hb : b ∉ Set.range (names x)) : val b = 0 := by
    simp only [val,outside x b hb,map_zero]
  have hm := Fintype.sum_of_injective (names x) (names x).injective (val ∘ names x) val he (fun _ => rfl)
  convert hm using 1
  congr 1

end Holant.Oracle.Routing
