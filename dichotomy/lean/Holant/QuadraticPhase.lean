import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Elimination of a quadratic phase by one polar character

Let χ(z) = B(x,z) and m be the multiplicative order of B(x,x).
Translation by m x preserves χ. Its multiplier on a χ-fiber is
Q(m x) χ(z)^m. Fibers with a nontrivial multiplier sum to zero.
The surviving fibers form a single orbit under translation by x.
This gives one recursive call on ker χ and a sum with m terms.

This is a variant of the Gauss-sum step in Section 2. It handles
cyclic and paired pivots in one argument and works directly in a field.
-/

set_option autoImplicit false

namespace Holant.Quadratic

variable {G K : Type} [AddCommGroup G] [Field K]

structure Phase (G K : Type) [AddCommGroup G] [Field K] where
  val : G → K
  pair : G → G → K
  nz : ∀ x, val x ≠ 0
  zero : val 0 = 1
  shift : ∀ x y, val (x+y) = val x * val y * pair x y
  symmetric : ∀ x y, pair x y = pair y x
  biadd : ∀ x y z, pair x (y+z) = pair x y * pair x z

namespace Phase

variable (Q : Phase G K)

theorem pair_ne (x y : G) : Q.pair x y ≠ 0 := by
  intro h
  exact Q.nz (x+y) (by rw [Q.shift,h,mul_zero])

@[simp] theorem pair_zero (x : G) : Q.pair x 0 = 1 := by
  have h := Q.shift x 0
  rw [add_zero,Q.zero,mul_one] at h
  exact mul_left_cancel₀ (Q.nz x) (h.symm.trans (mul_one _).symm)

@[simp] theorem zero_pair (x : G) : Q.pair 0 x = 1 := by
  rw [Q.symmetric,Q.pair_zero]

theorem add_pair (x y z : G) : Q.pair (x+y) z = Q.pair x z * Q.pair y z := by
  rw [Q.symmetric,Q.biadd,Q.symmetric z x,Q.symmetric z y]

theorem pair_neg (x y : G) : Q.pair x (-y) = (Q.pair x y)⁻¹ := by
  apply mul_left_cancel₀ (Q.pair_ne x y)
  rw [← Q.biadd,add_neg_cancel,Q.pair_zero,mul_inv_cancel₀ (Q.pair_ne _ _)]

theorem pair_sub (x y z : G) : Q.pair x (y-z) = Q.pair x y / Q.pair x z := by
  rw [sub_eq_add_neg,Q.biadd,Q.pair_neg,div_eq_mul_inv]

theorem pair_nsmul (x y : G) (n : ℕ) : Q.pair x (n • y) = Q.pair x y ^ n := by
  induction n with
  | zero => rw [zero_smul,Q.pair_zero,pow_zero]
  | succ n ih => rw [succ_nsmul,Q.biadd,ih,pow_succ]

theorem nsmul_pair (n : ℕ) (x y : G) : Q.pair (n • x) y = Q.pair x y ^ n := by
  rw [Q.symmetric,Q.pair_nsmul,Q.symmetric]

/-- The common zero level of one multiplicative character. -/
def kernel (x : G) : AddSubgroup G where
  carrier := {y | Q.pair x y = 1}
  zero_mem' := Q.pair_zero x
  add_mem' := by
    intro u v hu hv
    change Q.pair x u = 1 at hu
    change Q.pair x v = 1 at hv
    exact (Q.biadd x u v).trans (by rw [hu,hv,one_mul])
  neg_mem' := by
    intro u hu
    change Q.pair x u = 1 at hu
    exact (Q.pair_neg x u).trans (by rw [hu,inv_one])

theorem mem_kernel (x y : G) : y ∈ Q.kernel x ↔ Q.pair x y = 1 := Iff.rfl

theorem sub_mem_kernel (x y z : G) :
    y-z ∈ Q.kernel x ↔ Q.pair x y = Q.pair x z := by
  rw [Q.mem_kernel,Q.pair_sub,div_eq_one_iff_eq (Q.pair_ne x z)]

/-- Restrict after translating by a point of a surviving fiber. -/
def restrict (H : AddSubgroup G) (a : G) : Phase H K where
  val z := Q.val z * Q.pair a z
  pair u v := Q.pair u v
  nz z := mul_ne_zero (Q.nz z) (Q.pair_ne a z)
  zero := by change Q.val 0 * Q.pair a 0 = 1; rw [Q.zero,Q.pair_zero,one_mul]
  shift := by
    intro u v
    simp only [AddSubgroup.coe_add,Q.shift,Q.biadd]
    ring
  symmetric u v := Q.symmetric u v
  biadd u v z := Q.biadd u v z

theorem shift_restrict (H : AddSubgroup G) (a : G) (z : H) :
    Q.val (a+z) = Q.val a * (Q.restrict H a).val z := by
  rw [Q.shift,mul_assoc]
  rfl

def multiplier (x : G) (m : ℕ) (z : G) := Q.val (m • x) * Q.pair x z ^ m

theorem translate (x : G) (m : ℕ) (z : G) :
    Q.val (z + m • x) = Q.val z * Q.multiplier x m z := by
  rw [Q.shift,Q.pair_nsmul,Q.symmetric z x,mul_assoc]
  rfl

theorem multiplier_invariant {x : G} {m : ℕ} (h : Q.pair x x ^ m = 1) (z : G) :
    Q.multiplier x m (z + m • x) = Q.multiplier x m z := by
  rw [multiplier,multiplier,Q.biadd,Q.pair_nsmul,h,mul_one]

/-- Width of the finite sum outside the one recursive call. -/
noncomputable def width (x : G) := orderOf (Q.pair x x)

theorem width_root (x : G) : IsPrimitiveRoot (Q.pair x x) (Q.width x) :=
  IsPrimitiveRoot.orderOf _

theorem width_dvd {e : ℕ} (h : ∀ z : G, e • z = 0) (x : G) : Q.width x ∣ e := by
  apply orderOf_dvd_of_pow_eq_one
  rw [← Q.pair_nsmul,h,Q.pair_zero]

variable [Fintype G]

def gauss := ∑ z, Q.val z

theorem width_pos (x : G) : 0 < Q.width x := by
  have hd := Q.width_dvd (e := Fintype.card G) (fun _ => card_nsmul_eq_zero) x
  exact Nat.pos_of_dvd_of_pos hd Fintype.card_pos

theorem kernel_half {x y : G} (h : Q.pair x y ≠ 1) [Fintype (Q.kernel x)] :
    2 * Fintype.card (Q.kernel x) ≤ Fintype.card G := by
  have hs : Fintype.card (Q.kernel x) < Fintype.card G :=
    Fintype.card_subtype_lt (p := fun z => z ∈ Q.kernel x) (x := y) h
  have hd := (Q.kernel x).card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hd
  obtain ⟨k,hk⟩ := hd
  have hl : 2 ≤ k := by
    by_contra! hlt
    have he := Nat.mul_le_mul_left (Fintype.card (Q.kernel x))
      (show k ≤ 1 from Nat.le_of_lt_succ hlt)
    rw [← hk,Nat.mul_one] at he
    exact hs.not_ge he
  rw [hk,Nat.mul_comm 2]
  exact Nat.mul_le_mul_left _ hl

/-- The linear case has the standard character cancellation test. -/
theorem linear_zero (h : ∀ x y, Q.pair x y = 1) {x : G} (hx : Q.val x ≠ 1) :
    Q.gauss = 0 := by
  have he : Q.gauss * Q.val x = Q.gauss := by
    unfold gauss
    rw [Finset.sum_mul,← Equiv.sum_comp (Equiv.addRight x) Q.val]
    apply Finset.sum_congr rfl
    intro z _
    change Q.val z * Q.val x = Q.val (z+x)
    rw [Q.shift,h,mul_one]
  exact (mul_eq_zero.mp (show Q.gauss * (Q.val x - 1) = 0 by
    rw [mul_sub,mul_one,he,sub_self])).resolve_right (sub_ne_zero.mpr hx)

theorem trivial_gauss (h : ∀ x, Q.val x = 1) : Q.gauss = (Fintype.card G : K) := by
  simp [gauss,h]

/-- Telescoping cancels every fiber whose multiplier differs from one.
No division by a group cardinality occurs. -/
theorem filter_gauss [DecidableEq K] {x : G} {m : ℕ} (h : Q.pair x x ^ m = 1) :
    Q.gauss = ∑ z ∈ Finset.univ.filter (fun z => Q.multiplier x m z = 1), Q.val z := by
  let aux := fun z => Q.val z / (1 - Q.multiplier x m z)
  have he (z : G) :
      Q.val z = (if Q.multiplier x m z = 1 then Q.val z else 0) +
        (aux z - aux (z+m • x)) := by
    unfold aux
    rw [Q.translate,Q.multiplier_invariant h]
    by_cases hz : Q.multiplier x m z = 1
    · simp [hz]
    · rw [ite_eq_right hz,zero_add,← sub_div,← mul_one_sub,mul_div_cancel_right₀ _ (sub_ne_zero.mpr
        (Ne.symm hz))]
  unfold gauss
  calc
    _ = ∑ z, ((if Q.multiplier x m z = 1 then Q.val z else 0) +
        (aux z - aux (z+m • x))) := Finset.sum_congr rfl fun z _ => he z
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_filter]
      have hp := Equiv.sum_comp (Equiv.addRight (m • x)) aux
      change (∑ z, aux (z+m • x)) = ∑ z, aux z at hp
      rw [hp,sub_self,add_zero]

end Phase

namespace Phase

variable (Q : Phase G K) {x a : G} {m : ℕ}

/-- Points on a surviving orbit, enumerated once by a residue modulo m
and a kernel element. -/
def line (x a : G) (i : Fin m) (z : Q.kernel x) : G := a + i.val • x + z

theorem pair_line (i : Fin m) (z : Q.kernel x) :
    Q.pair x (Q.line x a i z) = Q.pair x a * Q.pair x x ^ i.val := by
  have hz : Q.pair x z = 1 := z.property
  rw [line,Q.biadd,hz,mul_one,Q.biadd,Q.pair_nsmul]

theorem val_line (i : Fin m) (z : Q.kernel x) :
    Q.val (Q.line x a i z) = Q.val (a + i.val • x) * (Q.restrict (Q.kernel x) a).val z := by
  have hz : Q.pair x z = 1 := z.property
  rw [line,Q.shift,Q.add_pair,Q.nsmul_pair,hz,one_pow,mul_one,mul_assoc]
  rfl

theorem line_survives (ha : Q.multiplier x m a = 1)
    (h : IsPrimitiveRoot (Q.pair x x) m) (i : Fin m) (z : Q.kernel x) :
    Q.multiplier x m (Q.line x a i z) = 1 := by
  have hp : (Q.pair x x ^ i.val) ^ m = 1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,h.pow_eq_one,one_pow]
  rw [multiplier,Q.pair_line,mul_pow,hp,mul_one]
  exact ha

theorem line_injective (h : IsPrimitiveRoot (Q.pair x x) m) (a : G) :
    Function.Injective (fun v : Fin m × Q.kernel x => Q.line x a v.1 v.2) := by
  rintro ⟨i,z⟩ ⟨j,w⟩ he
  change Q.line x a i z = Q.line x a j w at he
  have he' := congrArg (Q.pair x) he
  rw [Q.pair_line,Q.pair_line] at he'
  have hij := Fin.ext (h.pow_inj i.isLt j.isLt (mul_left_cancel₀ (Q.pair_ne x a) he'))
  subst j
  have ez : z = w := Subtype.ext (add_left_cancel he)
  rw [ez]

theorem line_surjective (hm : 0 < m) (ha : Q.multiplier x m a = 1)
    (h : IsPrimitiveRoot (Q.pair x x) m) (y : G) (hy : Q.multiplier x m y = 1) :
    ∃ i : Fin m, ∃ z : Q.kernel x, Q.line x a i z = y := by
  let : NeZero m := ⟨hm.ne'⟩
  have he : (Q.pair x y / Q.pair x a) ^ m = 1 := by
    rw [div_pow]
    exact (div_eq_one_iff_eq (pow_ne_zero _ (Q.pair_ne _ _))).mpr
      (mul_left_cancel₀ (Q.nz (m • x)) (hy.trans ha.symm))
  obtain ⟨k,hk,hk'⟩ := h.eq_pow_of_pow_eq_one he
  have hz : y - (a + k • x) ∈ Q.kernel x := by
    rw [Q.sub_mem_kernel,Q.biadd,Q.pair_nsmul,hk',mul_div_cancel₀ _ (Q.pair_ne _ _)]
  refine ⟨⟨k,hk⟩,⟨_,hz⟩,?_⟩
  exact add_sub_cancel _ _

/-- The only explicitly summed factor at this elimination step. -/
def outer (x a : G) (m : ℕ) : K := ∑ i : Fin m, Q.val (a + i.val • x)

variable [Fintype G]

theorem empty_fibers (h : IsPrimitiveRoot (Q.pair x x) m)
    (hn : ∀ z, Q.multiplier x m z ≠ 1) : Q.gauss = 0 := by
  classical
  rw [Q.filter_gauss h.pow_eq_one]
  simp [hn]

/-- Exact factorization with a single recursive call on the kernel. -/
theorem factor [Fintype (Q.kernel x)] (hm : 0 < m) (h : IsPrimitiveRoot (Q.pair x x) m)
    (ha : Q.multiplier x m a = 1) :
    Q.gauss = Q.outer x a m * (Q.restrict (Q.kernel x) a).gauss := by
  classical
  rw [Q.filter_gauss h.pow_eq_one]
  calc
    _ = ∑ v : Fin m × Q.kernel x, Q.val (Q.line x a v.1 v.2) := by
      symm
      apply Finset.sum_bij (fun v _ => Q.line x a v.1 v.2)
      · exact fun v _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,Q.line_survives ha h _ _⟩
      · exact fun _ _ _ _ he => Q.line_injective h a he
      · intro y hy
        obtain ⟨i,z,he⟩ := Q.line_surjective hm ha h y (Finset.mem_filter.mp hy).2
        exact ⟨(i,z),Finset.mem_univ _,he⟩
      · exact fun _ _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type,outer,gauss,Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => Q.val_line i z

end Phase

end Holant.Quadratic

