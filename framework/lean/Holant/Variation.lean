import Holant.Criterion

/-!
# One-loop variations in the closure of a gauge orbit

We compose contragredient gauges, extend the action to orbit closures by
continuity, and compute the exact coordinate change of an elementary
shear or scaling. The coefficients of the variation are complex bilinear.
-/

set_option autoImplicit false

noncomputable section

namespace Holant.Gauge

open _root_.Holant.Directed

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Compose the two direct matrices, and in the same order compose their
inverse transposes. -/
def compose (g h : Gauge D) : Gauge D where
  direct i j := ∑ k, g.direct i k * h.direct k j
  dual i j := ∑ k, g.dual i k * h.dual k j
  pair := by
    intro u v
    simp only [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply Eq.trans _ (h.pair u v)
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    have he (i j : D) : g.direct i k * h.direct k u * (g.dual i j * h.dual j v) =
        g.direct i k * g.dual i j * (h.direct k u * h.dual j v) := by ring
    simp only [he, ← Finset.sum_mul, g.pair]
    simp
  pair' := by
    intro u v
    simp only [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply Eq.trans _ (g.pair' u v)
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    have he (i j : D) : g.direct u k * h.direct k i * (g.dual v j * h.dual j i) =
        h.direct k i * h.dual j i * (g.direct u k * g.dual v j) := by ring
    simp only [he, ← Finset.sum_mul, h.pair']
    simp

theorem act_compose (g h : Bool → Gauge D) (T : Four D) :
    act g (act h T) = act (fun b => compose (g b) (h b)) T := by
  funext x
  unfold act
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  have he (p : Port) : kernel (fun b => compose (g b) (h b)) p (x p) (z p) =
      ∑ k, kernel h p k (z p) * kernel g p (x p) k := by
    rcases p with ⟨b,_|_⟩ <;> simp [kernel, compose, mul_comm]
  simp only [he, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum, mul_assoc]

theorem act_continuous (g : Bool → Gauge D) : Continuous (act g) := by
  apply continuous_pi
  intro x
  apply continuous_finsetSum
  intro y _
  exact (continuous_apply y).mul continuous_const

theorem act_mem_closure {T U : Four D} (h : U ∈ closure (orbit T))
    (g : Bool → Gauge D) : act g U ∈ closure (orbit T) := by
  have hs : IsClosed ((act g) ⁻¹' closure (orbit T)) :=
    isClosed_closure.preimage (act_continuous g)
  apply closure_minimal (s := orbit T) _ hs h
  rintro _ ⟨f,rfl⟩
  exact subset_closure ⟨_, (act_compose g f T).symm⟩

/-- The matrix I + x Eᵢⱼ. -/
def elementary (i j : D) (x : ℂ) (b c : D) : ℂ :=
  (if b = c then 1 else 0) + if b = i then (if j = c then x else 0) else 0

theorem elementary_sum (i j : D) (x : ℂ) (b : D) (f : D → ℂ) :
    ∑ k, elementary i j x b k * f k = f b + if b = i then x * f j else 0 := by
  by_cases h : b = i <;> simp [elementary, h, add_mul, ite_mul, Finset.sum_add_distrib]

omit [Fintype D] in
theorem elementary_transpose (i j : D) (x : ℂ) (b c : D) :
    elementary i j x b c = elementary j i x c b := by
  unfold elementary
  by_cases h : b = i <;> by_cases h' : j = c <;> simp [h, h', Ne.symm, eq_comm]

theorem elementary_pair (i j : D) (x y : ℂ)
    (hxy : x + y + (if i = j then x * y else 0) = 0) (u v : D) :
    ∑ k, elementary i j x u k * elementary j i y v k = if u = v then 1 else 0 := by
  rw [elementary_sum]
  by_cases hu : u = i
  · subst u
    by_cases hv : v = j
    · subst v
      calc
        _ = (if i = j then 1 else 0) + (x + y + (if i = j then x * y else 0)) := by
          by_cases he : i = j <;> simp [elementary, he, Ne.symm, eq_comm] <;> ring
        _ = _ := by rw [hxy, add_zero]
    · simp [elementary, hv, eq_comm]
  · simp [elementary, hu, Ne.symm hu, eq_comm]

def elementaryGauge (i j : D) (x y : ℂ)
    (hxy : x + y + (if i = j then x * y else 0) = 0) : Gauge D where
  direct := elementary i j x
  dual := elementary j i y
  pair' := elementary_pair i j x y hxy
  pair := by
    intro u v
    have hyx : x + y + (if j = i then x * y else 0) = 0 := by
      simpa only [eq_comm] using hxy
    refine Eq.trans ?_ (elementary_pair j i x y hyx u v)
    apply Finset.sum_congr rfl
    intro k _
    rw [elementary_transpose i j x k u, elementary_transpose j i y k v]

/-- Change one loop of a four-tensor. The polynomial formula is defined
for every pair of coefficients. -/
def vary (T : Four D) (a : Bool) (i j : D) (x y : ℂ) : Four D := fun z =>
  ∑ r, elementary i j x (z (a,false)) r *
    ∑ s, elementary j i y (z (a,true)) s * loop T a r s (z (!a,false)) (z (!a,true))

theorem loop_vary (T : Four D) (a : Bool) (i j : D) (x y : ℂ) (b c u v : D) :
    loop (vary T a i j x y) a b c u v =
      loop T a b c u v +
      (if b = i then x * loop T a j c u v else 0) +
      (if c = j then y * loop T a b i u v else 0) +
      (if b = i ∧ c = j then x * y * loop T a j i u v else 0) := by
  have he : loop (vary T a i j x y) a b c u v =
      ∑ r, elementary i j x b r * ∑ s, elementary j i y c s * loop T a r s u v := by
    cases a <;> rfl
  rw [he, elementary_sum, elementary_sum, elementary_sum]
  by_cases hb : b = i <;> by_cases hc : c = j <;> simp [hb, hc]
  ring

/-- Put the two ends of the varying loop first in a four-index sum. -/
private def reindexPort (a : Bool) : (D × D × D × D) ≃ (Port → D) where
  toFun w :=
    if a then Cover.args w.2.2.1 w.2.2.2 w.1 w.2.1
    else Cover.args w.1 w.2.1 w.2.2.1 w.2.2.2
  invFun z := (z (a,false), z (a,true), z (!a,false), z (!a,true))
  left_inv := by
    rintro ⟨r,s,u,v⟩
    cases a <;> rfl
  right_inv := by
    intro z
    funext p
    rcases p with ⟨_|_, _|_⟩ <;> cases a <;> rfl

def alongLoop (a : Bool) (g : Gauge D) (b : Bool) : Gauge D :=
  if b = a then g else identity

private theorem kernel_product (a : Bool) (g : Gauge D) (z : Port → D) (r s u v : D) :
    (∏ p, kernel (alongLoop a g) p (z p) (reindexPort a (r,s,u,v) p)) =
      if z (!a,true) = v then
        if z (!a,false) = u then g.direct (z (a,false)) r * g.dual (z (a,true)) s else 0
      else 0 := by
  cases a <;>
    simp [Fintype.prod_prod_type, kernel, alongLoop, identity,
      reindexPort, Cover.args] <;>
    split_ifs <;> ring

theorem act_along_loop (T : Four D) (a : Bool) (g : Gauge D) (z : Port → D) :
    act (alongLoop a g) T z =
      ∑ r, g.direct (z (a,false)) r *
        ∑ s, g.dual (z (a,true)) s * loop T a r s (z (!a,false)) (z (!a,true)) := by
  have he (r s u v : D) : T (reindexPort a (r,s,u,v)) = loop T a r s u v := by
    cases a <;> rfl
  unfold act
  rw [← (reindexPort a).sum_comp]
  simp only [Fintype.sum_prod_type, kernel_product, he]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [mul_ite]
  ring

theorem vary_mem {T U : Four D} (h : U ∈ closure (orbit T))
    (a : Bool) (i j : D) (x y : ℂ) (hxy : x + y + (if i = j then x * y else 0) = 0) :
    vary U a i j x y ∈ closure (orbit T) := by
  let g := elementaryGauge i j x y hxy
  have he : vary U a i j x y = act (alongLoop a g) U := by
    funext z
    rw [act_along_loop]
    rfl
  rw [he]
  exact act_mem_closure h _

/-- Off the diagonal the inverse shear has coefficient -x. -/
theorem shear_mem {T U : Four D} (h : U ∈ closure (orbit T))
    (a : Bool) (i j : D) (hij : i ≠ j) (x : ℂ) :
    vary U a i j x (-x) ∈ closure (orbit T) :=
  vary_mem h a i j x (-x) (by simp [hij])

/-- At a diagonal position the direct and dual factors are z and z⁻¹. -/
theorem scaling_mem {T U : Four D} (h : U ∈ closure (orbit T))
    (a : Bool) (i : D) (z : ℂ) (hz : z ≠ 0) :
    vary U a i i (z - 1) (z⁻¹ - 1) ∈ closure (orbit T) := by
  apply vary_mem h
  rw [ite_eq_left rfl]
  calc
    _ = z * z⁻¹ - 1 := by ring
    _ = 0 := by rw [mul_inv_cancel₀ hz, sub_self]

end Holant.Gauge

end

