import Holant.ChannelFlagArray

/-!
# The local flag constraint

For one tuple of blocks we keep the mixed tensor in reference coordinates.
Testing its support in a single adapted frame suffices. The feasible
region is closed and convex on common apartments, so the coordinate
barycenters from an LP distribution are feasible as well.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration

open Module Finset

variable {K I J : Type} [Field K] {V : J → Type}
  [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]

theorem signed_mix (a : Bool) (x y t : ℝ) :
    signed a ((1-t)*x + t*y) = (1-t)*signed a x + t*signed a y := by
  cases a <;> simp [signed]
  ring

variable {x y z : Tuple K V} {b c : Frames K V}

theorem closed_fits (b : Frames K V) : IsClosed {x | Fits x b} :=
  closed_all fun j => (closed_adapted (b j)).preimage (continuous_apply (A := fun l => Flag K (V l)) j)

namespace Table

variable [Fintype I] [DecidableEq I] {p : I → J} {a : I → Bool}
  {f : Coords K V p → K}

def Safe (p : I → J) (a : I → Bool) (b : Frames K V) (f : Coords K V p → K)
    (x : Tuple K V) (c : Frames K V) : Prop :=
  ∀ r, transform p a b c f r ≠ 0 → weight p a x c r ≤ 0

def feasible (p : I → J) (a : I → Bool) (b : Frames K V) (f : Coords K V p → K) :
    Set (Tuple K V) := {x | ∃ c, Fits x c ∧ Safe p a b f x c}

theorem feasible_iff (hc : Fits x c) : x ∈ feasible p a b f ↔ Safe p a b f x c := by
  refine ⟨?_,fun h => ⟨c,hc,h⟩⟩
  rintro ⟨d,hd,hs⟩ r hr
  rw [← compose (c := d)] at hr
  obtain ⟨s,ns,hle⟩ := lowers hd hc hr
  exact hle.trans (hs s ns)

omit [DecidableEq I] in
theorem continuous_weight (p : I → J) (a : I → Bool) (b : Frames K V) (r : Coords K V p) :
    Continuous (fun x => weight p a x b r) := by
  refine continuous_finsetSum _ fun i _ => ?_
  have h := (continuous_ht (K := K) (b (p i) (r i))).comp
    (continuous_apply (A := fun j => Flag K (V j)) (p i))
  cases he : a i
  · exact h
  · exact h.neg

theorem closed_safe (p : I → J) (a : I → Bool) (b c : Frames K V)
    (f : Coords K V p → K) : IsClosed {x | Safe p a b f x c} := by
  unfold Safe
  refine closed_all fun r => ?_
  by_cases h : transform p a b c f r = 0
  · simp [h]
  · simpa [h] using isClosed_le (continuous_weight p a c r) (continuous_const (y := 0))

omit [DecidableEq I] in
theorem weight_mix (p : I → J) (a : I → Bool) (r : Coords K V p) {t : ℝ}
    (h : ∀ j l, (z j).ht (c j l) = (1-t)*(x j).ht (c j l) + t*(y j).ht (c j l)) :
    weight p a z c r = (1-t)*weight p a x c r + t*weight p a y c r := by
  simp only [weight,h,signed_mix,mul_sum,sum_add_distrib]

theorem interpolate (hx : x ∈ feasible p a b f) (hy : y ∈ feasible p a b f)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (hz : ∀ j, Between (x j) (y j) (z j) t) :
    z ∈ feasible p a b f := by
  unfold Between at hz
  choose d hd using hz
  refine ⟨d,fun j => (hd j).2.2.1,fun r hr => ?_⟩
  rw [weight_mix p a r (fun j => (hd j).2.2.2)]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu)
    ((feasible_iff (c := d) (fun j => (hd j).1)).mp hx r hr))
    (mul_nonpos_of_nonneg_of_nonpos ht
      ((feasible_iff (c := d) (fun j => (hd j).2.1)).mp hy r hr))

variable [Finite J] [∀ j, Finite (V j)]

theorem region (p : I → J) (a : I → Bool) (b : Frames K V) (f : Coords K V p → K) :
    Region (feasible p a b f) := by
  let _ : ∀ j, Finite (Basis (Index K (V j)) K (V j)) := fun j =>
    Finite.of_injective (fun b : Basis (Index K (V j)) K (V j) => (⇑b))
      (fun _ _ h => DFunLike.ext _ _ (congrFun h))
  refine ⟨?_,fun hx hy ht hu hz => interpolate hx hy ht hu hz⟩
  have e : feasible p a b f = ⋃ c, {x | Fits x c} ∩ {x | Safe p a b f x c} := by
    ext x
    simp [feasible]
  rw [e]
  exact isClosed_iUnion_of_finite fun c => (closed_fits c).inter (closed_safe p a b c f)

end Table

end Holant.Channel.Filtration
