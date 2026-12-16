import Holant.QuadraticCosets
import Holant.QuadraticAlgorithm

/-!
# Evaluation of products of coset-supported quadratic weights

This module joins the affine solver and the generator algorithm. A weight only
supplies its entry oracle, a local support equation, and a proof that on this
coset its values are a scalar times a translated quadratic phase. The phase
oracle actually used by the evaluation is reconstructed from the entries.
Repeated arguments of a local constraint are allowed by pullback along an
arbitrary additive homomorphism.
-/

set_option autoImplicit false

namespace Holant.Quadratic

variable {G A K : Type} [AddCommGroup G] [AddCommGroup A] [Field K] {b : ℕ}

namespace Phase

def one : Phase G K where
  val _ := 1
  pair _ _ := 1
  nz _ := one_ne_zero
  zero := rfl
  shift _ _ := by simp
  symmetric _ _ := rfl
  biadd _ _ _ := by simp

def times (P Q : Phase G K) : Phase G K where
  val z := P.val z * Q.val z
  pair x y := P.pair x y * Q.pair x y
  nz z := mul_ne_zero (P.nz z) (Q.nz z)
  zero := by rw [P.zero,Q.zero,one_mul]
  shift := by
    intro x y
    rw [P.shift,Q.shift]
    ac_rfl
  symmetric x y := by rw [P.symmetric,Q.symmetric]
  biadd := by
    intro x y z
    rw [P.biadd,Q.biadd]
    ac_rfl

def pull (Q : Phase G K) (f : A →+ G) : Phase A K where
  val x := Q.val (f x)
  pair x y := Q.pair (f x) (f y)
  nz x := Q.nz _
  zero := by rw [map_zero,Q.zero]
  shift x y := by rw [map_add,Q.shift]
  symmetric _ _ := Q.symmetric _ _
  biadd _ _ _ := by rw [map_add,Q.biadd]

def translateBy (Q : Phase G K) (z : G) : Phase G K where
  val x := Q.val x * Q.pair z x
  pair := Q.pair
  nz x := mul_ne_zero (Q.nz x) (Q.pair_ne z x)
  zero := by rw [Q.zero,Q.pair_zero,one_mul]
  shift := by
    intro x y
    rw [Q.shift,Q.biadd]
    ac_rfl
  symmetric := Q.symmetric
  biadd := Q.biadd

theorem translateBy_val (Q : Phase G K) (z x : G) :
    Q.val (z+x) = Q.val z * (Q.translateBy z).val x := by
  rw [Q.shift,mul_assoc]
  rfl

/-- The polar character table is obtained with three scalar queries. -/
def fromEntries (v : G → K) (h : ∃ Q : Phase G K, ∀ z, v z = Q.val z) : Phase G K where
  val := v
  pair x y := v (x+y) / (v x * v y)
  nz := by obtain ⟨Q,hQ⟩ := h; intro x; rw [hQ]; exact Q.nz _
  zero := by obtain ⟨Q,hQ⟩ := h; rw [hQ,Q.zero]
  shift := by
    obtain ⟨Q,hQ⟩ := h
    intro x y
    simp only [hQ,mul_div_cancel₀ _ (mul_ne_zero (Q.nz x) (Q.nz y))]
  symmetric := by intro x y; rw [add_comm,mul_comm]
  biadd := by
    obtain ⟨Q,hQ⟩ := h
    have he : ∀ x y, v (x+y) / (v x * v y) = Q.pair x y := by
      intro x y
      rw [hQ,hQ,hQ,Q.shift,mul_div_cancel_left₀ _ (mul_ne_zero (Q.nz x) (Q.nz y))]
    intro x y z
    rw [he,he,he,Q.biadd]

end Phase

/-- A local table. The final property is witnessed only in the correctness proof. -/
structure Weight (G K : Type) [AddCommGroup G] [Field K] (b : ℕ) where
  eqn : Equation G b
  val : G → K
  support : ∀ z, val z ≠ 0 ↔ eqn.Holds z
  quadratic : ∀ z, eqn.Holds z → ∃ Q : Phase eqn.code.kernel K,
    ∀ u : eqn.code.kernel, val (z+u) = val z * Q.val u

namespace Weight

variable (w : Weight G K b) (L : List (Weight G K b))

def product (z : G) : K := (L.map (fun w => w.val z)).prod

theorem product_ne (z : G) :
    product L z ≠ 0 ↔ ∀ w ∈ L, w.eqn.Holds z := by
  induction L with
  | nil => simp [product]
  | cons w L ih =>
    change w.val z * product L z ≠ 0 ↔ _
    rw [mul_ne_zero_iff,w.support,ih,List.forall_mem_cons]

def Suitable (S : Cell G) : Prop := ∀ z, S.Contains z ↔ ∀ w ∈ L, w.eqn.Holds z

theorem point_holds {S : Cell G} (hs : Suitable L S) (u : S.A) :
    ∀ w ∈ L, w.eqn.Holds (S.point u) := (hs _).mp ⟨u,rfl⟩

theorem offset_holds {S : Cell G} (hs : Suitable L S) :
    ∀ w ∈ L, w.eqn.Holds S.offset := (hs _).mp ⟨0,by rw [Cell.point,map_zero,add_zero]⟩

theorem local_phase (S : Cell G) (hs : ∀ z, S.Contains z → w.eqn.Holds z) :
    ∃ Q : Phase S.A K, ∀ u, w.val (S.point u) = w.val S.offset * Q.val u := by
  have h0 := hs S.offset ⟨0,by rw [Cell.point,map_zero,add_zero]⟩
  obtain ⟨Q,hQ⟩ := w.quadratic _ h0
  have hi : ∀ u, S.linear u ∈ w.eqn.code.kernel := by
    intro u
    have hu := hs (S.point u) ⟨u,rfl⟩
    have hd := (w.eqn.code.sub_mem_kernel _ _).mpr
      (show w.eqn.code.color (S.point u) = w.eqn.code.color S.offset from Eq.trans hu (Eq.symm h0))
    rwa [Cell.point,add_sub_cancel_left] at hd
  let f := S.linear.codRestrict w.eqn.code.kernel hi
  exact ⟨Q.pull f,fun u => hQ (f u)⟩

theorem product_phase (S : Cell G)
    (hs : ∀ z, S.Contains z → ∀ w ∈ L, w.eqn.Holds z) :
    ∃ Q : Phase S.A K, ∀ u, product L (S.point u) = product L S.offset * Q.val u := by
  induction L with
  | nil => exact ⟨Phase.one,fun _ => (one_mul _).symm⟩
  | cons w L ih =>
    obtain ⟨P,hP⟩ := w.local_phase S (fun z hz => hs z hz w List.mem_cons_self)
    obtain ⟨Q,hQ⟩ := ih (fun z hz t ht => hs z hz t (List.mem_cons_of_mem _ ht))
    refine ⟨P.times Q,?_⟩
    intro u
    change w.val (S.point u) * product L (S.point u) =
      w.val S.offset * product L S.offset * (P.val u * Q.val u)
    rw [hP,hQ]
    ac_rfl

def phase (S : Cell G) (hs : Suitable L S) : Phase S.A K :=
  Phase.fromEntries (fun u => product L (S.point u) / product L S.offset) (by
    obtain ⟨Q,hQ⟩ := product_phase L S (fun z hz => (hs z).mp hz)
    have h0 := (product_ne L S.offset).mpr (offset_holds L hs)
    refine ⟨Q,?_⟩
    intro u
    rw [hQ,mul_div_cancel_left₀ _ h0])

theorem phase_value (S : Cell G) (hs : Suitable L S) (u : S.A) :
    product L (S.point u) = product L S.offset * (phase L S hs).val u := by
  exact (mul_div_cancel₀ _ ((product_ne L S.offset).mpr (offset_holds L hs))).symm


variable [DecidableEq K] {e : ℕ} (he : 0 < e) (hb : ∀ z : G, e • z = 0)

def input (S : Cell G) (hs : Suitable L S) : Input K e where
  G := S.A
  Q := phase L S hs
  L := S.L
  order := S.order
  spans := S.span
  exponent u := S.inj (by rw [map_nsmul,hb,map_zero])

def onCell (S : Cell G) (hs : Suitable L S) : K :=
  product L S.offset * (input L hb S hs).evaluate he

theorem onCell_correct [Fintype G] (S : Cell G) (hc : S.Counted) (hs : Suitable L S) :
    onCell L he hb S hs = ∑ z, product L z := by
  classical
  let fa : Fintype S.A := @Fintype.ofFinite S.A S.finite
  let I := input L hb S hs
  have ho : I.order = Fintype.card S.A :=
    Eq.trans hc Nat.card_eq_fintype_card
  have hr : (input L hb S hs).evaluate he = ∑ u, (phase L S hs).val u :=
    @Input.evaluate_correct K _ _ e I he fa ho
  rw [onCell,hr,Finset.mul_sum]
  refine Fintype.sum_of_injective S.point S.point_injective _ _ ?_
    (fun u => (phase_value L S hs u).symm)
  intro z hz
  by_contra h
  exact hz ((hs z).mpr ((product_ne L z).mp h))

variable (gens : List G) (span : Spans gens) {n : ℕ} (hn : n = Nat.card G)

def solveSupport : Option (Cell G) := Cell.solve (L.map Weight.eqn) (Cell.start gens span n)

include hn in
theorem support_correct [Finite G] :
    match solveSupport L gens span (n := n) with
    | none => ∀ z, product L z = 0
    | some S => S.Counted ∧ S.L.length ≤ gens.length + L.length * (b+1)^2 ∧ Suitable L S := by
  have h := (Cell.start gens span n).solve_correct (Cell.start_counted span hn) (L.map Weight.eqn)
  unfold solveSupport
  cases hr : Cell.solve (L.map Weight.eqn) (Cell.start gens span n) with
  | none =>
    rw [hr] at h
    intro z
    by_contra hne
    apply h z (Cell.start_contains gens span n z)
    intro E hE
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hE
    exact (product_ne L z).mp hne w hw
  | some S =>
    rw [hr] at h
    obtain ⟨hc,hl,hs⟩ := h
    refine ⟨hc,by simpa only [Cell.start,List.length_map] using hl,?_⟩
    intro z
    rw [hs]
    simp only [Cell.start_contains,true_and,List.forall_mem_map]

include hn in
theorem support_some [Finite G] {S : Cell G}
    (h : solveSupport L gens span (n := n) = some S) : S.Counted ∧ Suitable L S := by
  have hs := support_correct L gens span hn
  rw [h] at hs
  exact ⟨hs.1,hs.2.2⟩

/-- Exact evaluation from the order, generators, exponent bound and local tables. -/
def evaluate [Finite G] : K :=
  match h : solveSupport L gens span (n := n) with
  | none => 0
  | some S => onCell L he hb S (support_some L gens span hn h).2

theorem evaluate_correct [Fintype G] :
    evaluate L he hb gens span hn = ∑ z, product L z := by
  unfold evaluate
  split
  next h =>
    have hs := support_correct L gens span hn
    rw [h] at hs
    exact (Finset.sum_eq_zero fun z _ => hs z).symm
  next S h => exact onCell_correct L he hb S (support_some L gens span hn h).1 _

end Weight

end Holant.Quadratic

