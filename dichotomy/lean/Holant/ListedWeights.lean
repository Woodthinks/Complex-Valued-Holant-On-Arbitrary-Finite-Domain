import Holant.ListedRefine
import Holant.ListedNode

/-! Computing the zero layer of a rational weight by signed local sums. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
open Oracle Oracle.Book Physical
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

namespace Data
variable {X Y : Type} {enc : X → Word} {code : Y → Word} {S : X → Data D}
  {v : ∀ x, (S x).W} {i : ∀ x, (S x).I (v x)}
  {e : ∀ x, (S x).C × D}

variable {w : ∀ x, (S x).C → D → ℚ}
  {t : ∀ x, (S x).I (v x) → D}

def lifted (d : Data D) (q : d.C → D → ℚ) := fun c i => (q c i : ℝ)

structure Weights (enc : X → Word) (S : X → Data D) (w : ∀ x, (S x).C → D → ℚ) : Prop where
  get : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (c : ∀ y, (S (r y)).C) (a : Y → D),
    Computes code (fun y => enc (r y)) → Read code (fun y => (S (r y)).wires) c →
    Tests code a → RatBits code (fun y => w (r y) (c y) (a y))

variable (g : Weights enc S w)
include g

omit [Fintype D] [DecidableEq D] [Nonempty D] in
theorem Weights.read (r : Y → X) (hr : Computes code (fun y => enc (r y))) :
    Weights code (fun y => S (r y)) (fun y => w (r y)) :=
  ⟨fun t c a ht => g.get (r ∘ t) c a (hr.read t ht)⟩

variable (h : InputData enc S)
include h

omit [DecidableEq D] in
theorem Weights.refinement {c : ∀ x, (S x).C} (hc : Read enc (fun x => (S x).wires) c) :
    Tests enc (fun x => refined ((S x).label (c x)) (w x (c x))) :=
  refined_bits (h.labels id c (.identity _) hc) fun i =>
    g.get id c (fun _ => i) (.identity _) hc (.const _ _)

omit [DecidableEq D] in
theorem Weights.zero (hv : Read enc (fun x => (S x).nodes) v)
    (ht : Read enc (fun x => (S x).localTable (v x)) t) :
    Tests enc (fun x => degree (S x).pin ((S x).lifted (w x)) (v x) (t x) = 0) := by
  let f := fun x i => w x (edge (S x).pin (v x) i) (t x i)
  let z := fun x i => if dual (S x).pin (v x) i then (0:ℚ) - f x i else f x i
  have l := h.pos id _ (Builds.identity _) hv
  have m : RatBits enc (fun x => ∑ i, z x i) := by
    apply Book.ratSum l
    intro Y code r i hr hi
    obtain ⟨he,hd⟩ := h.pin r _ i hr (hv.read r hr) hi
    have av := Book.lookup (l.read r hr) (ht.read r hr) hi
    have a := Book.known av
    have k := g.get r _ _ hr he a
    exact RatBits.choose (hd.map (· = true)) ((RatBits.const _ 0).sub k) k
  apply (m.eq (.const _ 0)).iff
  intro x
  have e : degree (S x).pin ((S x).lifted (w x)) (v x) (t x) = ↑(∑ i, z x i) := by
    rw [degree,Rat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hdi : dual (S x).pin (v x) i <;> simp [signed,lifted,z,f,hdi]
  rw [e,Rat.cast_eq_zero]

omit [DecidableEq D] in
theorem Weights.grade (hv : Read enc (fun x => (S x).nodes) v)
    (ht : Read enc (fun x => (S x).localTable (v x)) t)
    {f : ∀ x, Input (S x).K D (S x).I}
    (hf : (order S).Val enc (fun x => f x (v x) (t x))) :
    (order S).Val enc (fun x => Physical.grade (S x).pin (f x) ((S x).lifted (w x)) (v x) (t x)) :=
  Oracle.Index.Item.choose (g.zero h hv ht) hf h.ops.zero

end Data
end Holant.Channel.Filtration
