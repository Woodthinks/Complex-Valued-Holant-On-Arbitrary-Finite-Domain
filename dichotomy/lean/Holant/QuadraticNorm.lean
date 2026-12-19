import Holant.QuadraticFourier

/-!
# The reciprocal quadratic sum

A nonvanishing quadratic sum has a nonvanishing reciprocal sum over any field
in which the finite group order is nonzero. Their product is the group order
times the order of the radical. This detects the support of a registered
contraction using the doubled table, without complex conjugation in the field.
-/

set_option autoImplicit false

namespace Holant.Quadratic

variable {G K : Type} [AddCommGroup G] [Field K]

theorem divisor_unit {n d : ℕ} (hn : (n : K) ≠ 0) (hd : d ∣ n) : (d : K) ≠ 0 := by
  obtain ⟨m,hm⟩ := hd
  exact fun h => hn (by rw [hm,Nat.cast_mul,h,zero_mul])

namespace Phase

variable (Q : Phase G K)

def radical : AddSubgroup G where
  carrier := {x | ∀ y, Q.pair x y = 1}
  zero_mem' := Q.zero_pair
  add_mem' := by
    intro x y hx hy z
    rw [Q.add_pair,hx z,hy z,one_mul]
  neg_mem' := by
    intro x hx z
    rw [Q.symmetric,Q.pair_neg,Q.symmetric,hx z,inv_one]

theorem mem_radical (x : G) : x ∈ Q.radical ↔ ∀ y, Q.pair x y = 1 := Iff.rfl

variable [Fintype G]

theorem polar_cancel {x : G} (h : x ∉ Q.radical) : (∑ y, Q.pair x y) = 0 := by
  obtain ⟨z,hz⟩ := not_forall.mp (mt (Q.mem_radical x).mpr h)
  have hm : (∑ y, Q.pair x y) * Q.pair x z = ∑ y, Q.pair x y := by
    rw [Finset.sum_mul]
    exact (Finset.sum_congr rfl (fun y _ => (Q.biadd x y z).symm)).trans
      (Equiv.sum_comp (Equiv.addRight z) (Q.pair x))
  exact (mul_eq_zero.mp (show (∑ y, Q.pair x y) * (Q.pair x z - 1) = 0 by
    rw [mul_sub,mul_one,hm,sub_self])).resolve_right (sub_ne_zero.mpr hz)

theorem radical_trivial (h : Q.gauss ≠ 0) {x : G} (hx : x ∈ Q.radical) : Q.val x = 1 := by
  apply mul_right_cancel₀ h
  rw [one_mul,gauss,Finset.mul_sum]
  refine (Finset.sum_congr rfl ?_).trans (Equiv.sum_comp (Equiv.addLeft x) Q.val)
  intro y _
  change Q.val x * Q.val y = Q.val (x+y)
  rw [Q.shift,(Q.mem_radical _).mp hx y,mul_one]

def reciprocal := ∑ x, (Q.val x)⁻¹

theorem polar_product :
    Q.gauss * Q.reciprocal = ∑ x, Q.val x * ∑ y, Q.pair x y := by
  rw [gauss,reciprocal,Finset.sum_mul_sum,Finset.sum_comm]
  calc
    _ = ∑ y, ∑ x, Q.val x * Q.pair x y := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← Equiv.sum_comp (Equiv.addRight y) (fun x => Q.val x * (Q.val y)⁻¹)]
      apply Finset.sum_congr rfl
      intro x _
      change Q.val (x+y) * (Q.val y)⁻¹ = _
      rw [Q.shift,mul_right_comm _ (Q.pair x y),mul_assoc _ (Q.val y),
        mul_inv_cancel₀ (Q.nz y),mul_one]
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]

theorem gauss_product (h : Q.gauss ≠ 0) :
    Q.gauss * Q.reciprocal = (Nat.card Q.radical : K) * Fintype.card G := by
  classical
  let fr : Fintype Q.radical := Fintype.ofFinite _
  rw [Q.polar_product,Nat.card_eq_fintype_card]
  have hs : (∑ _ : Q.radical, (Fintype.card G : K)) =
      ∑ x, Q.val x * ∑ y, Q.pair x y := by
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro x hx
      have hn : x ∉ Q.radical := fun hx' => hx ⟨⟨x,hx'⟩,rfl⟩
      rw [Q.polar_cancel hn,mul_zero]
    · intro x
      simp only [Q.radical_trivial h x.property,(Q.mem_radical _).mp x.property,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,one_mul]
  rw [← hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem reciprocal_ne (hG : (Fintype.card G : K) ≠ 0) (h : Q.gauss ≠ 0) :
    Q.reciprocal ≠ 0 := by
  have hd := Q.radical.card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card (α := G)] at hd
  have hn := mul_ne_zero (divisor_unit hG hd) hG
  exact fun hz => hn (by rw [← Q.gauss_product h,hz,mul_zero])

end Phase

/-- Paired entries have the same support and constant live products. -/
structure Paired (v w : G → K) : Prop where
  live : ∀ z, v z ≠ 0 ↔ w z ≠ 0
  flat : ∀ x y, v x ≠ 0 → v y ≠ 0 → v x * w x = v y * w y

namespace Paired

variable {v w : G → K} {y : G} (P : Paired v w) (T : Chart v y)

include P T in
theorem reciprocal (u : T.H) : w (y+u) = w y * (T.phase.val u)⁻¹ := by
  apply mul_left_cancel₀ (mul_ne_zero T.nz (T.phase.nz u))
  rw [← T.phase_value]
  have h := P.flat (y+u) y u.property T.nz
  rw [h,T.phase_value]
  have hz := T.phase.nz u
  field_simp

end Paired

namespace Chart

variable {v w : G → K} {y : G} (T : Chart v y) [Fintype G] [Fintype T.H]

theorem sum : (∑ z, v z) = v y * T.phase.gauss := by
  rw [Phase.gauss,Finset.mul_sum]
  symm
  refine Fintype.sum_of_injective (fun u : T.H => y+u)
    (fun _ _ h => Subtype.ext (add_left_cancel h)) _ _ ?_ (fun u => (T.phase_value u).symm)
  intro x hx
  by_contra hn
  exact hx ⟨⟨x-y,(T.live_iff x).mp hn⟩,add_sub_cancel _ _⟩

theorem dual_sum (P : Paired v w) : (∑ z, w z) = w y * T.phase.reciprocal := by
  rw [Phase.reciprocal,Finset.mul_sum]
  symm
  refine Fintype.sum_of_injective (fun u : T.H => y+u)
    (fun _ _ h => Subtype.ext (add_left_cancel h)) _ _ ?_ (fun u => (P.reciprocal T u).symm)
  intro x hx
  by_contra hn
  exact hx ⟨⟨x-y,(T.live_iff x).mp ((P.live x).mpr hn)⟩,add_sub_cancel _ _⟩

omit [Fintype T.H] in
include T in
theorem dual_live (P : Paired v w) (hG : (Fintype.card G : K) ≠ 0) (h : (∑ z, v z) ≠ 0) :
    (∑ z, w z) ≠ 0 := by
  classical
  let fa : Fintype T.H := Fintype.ofFinite _
  have hd := T.H.card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hd
  have hg : T.phase.gauss ≠ 0 := fun hz => h (by rw [T.sum,hz,mul_zero])
  rw [T.dual_sum P]
  exact mul_ne_zero ((P.live _).mp T.nz) (T.phase.reciprocal_ne (divisor_unit hG hd) hg)

end Chart

section Products

variable {ι : Type} [Fintype ι] {v w : ι → G → K}

omit [AddCommGroup G] in
theorem Paired.product (h : ∀ i, Paired (v i) (w i)) :
    Paired (fun z => ∏ i, v i z) (fun z => ∏ i, w i z) := by
  constructor
  · intro z
    simp only [Finset.prod_ne_zero_iff]
    exact forall_congr' fun i => forall_congr' fun _ => (h i).live z
  · intro x y hx hy
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi => (h i).flat x y
      (Finset.prod_ne_zero_iff.mp hx i hi) (Finset.prod_ne_zero_iff.mp hy i hi)

theorem Ratio.product {u : G} (h : ∀ i, Ratio (v i) u) : Ratio (fun z => ∏ i, v i z) u := by
  unfold Ratio at h
  choose c f hc hf ha hr using h
  refine ⟨∏ i, c i,fun z => ∏ i, f i z,Finset.prod_ne_zero_iff.mpr (fun i _ => hc i),
    fun z => Finset.prod_ne_zero_iff.mpr (fun i _ => hf i z),?_,?_⟩
  · intro z t
    simp only [ha,Finset.prod_mul_distrib]
  · intro z
    simp only [hr,Finset.prod_mul_distrib]

theorem Chart.product {y : G} (h : ∀ i, Chart (v i) y) :
    Chart (fun z => ∏ i, v i z) y := by
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => (h i).nz),?_⟩
  intro u hu
  exact Ratio.product fun i => (h i).shift _ (Finset.prod_ne_zero_iff.mp hu i (Finset.mem_univ _))

variable {A : Type} [AddCommGroup A] {p q : A → K}

omit [AddCommGroup G] [AddCommGroup A] in
theorem Paired.pull (h : Paired p q) (f : G → A) : Paired (p ∘ f) (q ∘ f) :=
  ⟨fun z => h.live (f z),fun _ _ => h.flat _ _⟩

theorem Chart.pull (f : G →+ A) {y : G} (h : Chart p (f y)) : Chart (p ∘ f) y := by
  refine ⟨h.nz,?_⟩
  intro u hu
  rw [Function.comp_apply,map_add] at hu
  obtain ⟨c,g,hc,hg,ha,hr⟩ := h.shift _ hu
  refine ⟨c,g ∘ f,hc,fun z => hg _,?_,?_⟩
  · intro z t
    simp only [Function.comp_apply,map_add,ha]
  · intro z
    simp only [Function.comp_apply,map_add,hr]

end Products

end Holant.Quadratic

