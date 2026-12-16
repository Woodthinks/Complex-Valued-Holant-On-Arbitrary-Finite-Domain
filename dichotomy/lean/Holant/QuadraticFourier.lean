import Holant.QuadraticLocal
import Mathlib.Tactic.FieldSimp

/-!
# Polarization by finite Fourier inversion

Let v be a ket and w a dual row. A generalized Pauli operator translates by a
and multiplies the entry at x by χ(b,x). If every operator of nonzero expectation
preserves the ket line, Fourier inversion supplies a character ratio for every
shift between live entries. This works in the residue field itself when the
character group order is invertible. The proof does not count stabilizers.
-/

set_option autoImplicit false

namespace Holant.Quadratic

variable {G B K : Type} [AddCommGroup G] [AddCommGroup B] [Field K]

structure Characters (G B K : Type) [AddCommGroup G] [AddCommGroup B] [Field K] where
  val : B → G → K
  nz : ∀ b x, val b x ≠ 0
  add : ∀ b x y, val b (x+y) = val b x * val b y
  left : ∀ b c x, val (b+c) x = val b x * val c x
  separates : ∀ x ≠ 0, ∃ b, val b x ≠ 1

namespace Characters

variable (P : Characters G B K)

@[simp] theorem zero (b : B) : P.val b 0 = 1 := by
  apply mul_left_cancel₀ (P.nz b 0)
  rw [← P.add,zero_add,mul_one]

@[simp] theorem zero_left (x : G) : P.val 0 x = 1 := by
  apply mul_left_cancel₀ (P.nz 0 x)
  rw [← P.left,zero_add,mul_one]

theorem neg (b : B) (x : G) : P.val b (-x) = (P.val b x)⁻¹ := by
  apply mul_left_cancel₀ (P.nz b x)
  rw [← P.add,add_neg_cancel,P.zero,mul_inv_cancel₀ (P.nz _ _)]

theorem sub (b : B) (x y : G) : P.val b (x-y) = P.val b x / P.val b y := by
  rw [sub_eq_add_neg,P.add,P.neg,div_eq_mul_inv]

variable [Fintype B]

theorem orthogonal {x : G} (h : x ≠ 0) : (∑ b, P.val b x) = 0 := by
  obtain ⟨c,hc⟩ := P.separates x h
  have he : (∑ b, P.val b x) * P.val c x = ∑ b, P.val b x := by
    rw [Finset.sum_mul]
    exact (Finset.sum_congr rfl (fun b _ => (P.left b c x).symm)).trans
      (Equiv.sum_comp (Equiv.addRight c) (fun b => P.val b x))
  exact (mul_eq_zero.mp (show (∑ b, P.val b x) * (P.val c x - 1) = 0 by
    rw [mul_sub,mul_one,he,sub_self])).resolve_right (sub_ne_zero.mpr hc)

variable [Fintype G]

/-- Bilinear expectation. The given dual can be obtained before reduction. -/
def expectation (v w : G → K) (a : G) (b : B) :=
  ∑ x, w (x+a) * P.val b x * v x

theorem inversion (v w : G → K) (a y : G) :
    (∑ b, P.expectation v w a b * P.val b (-y)) =
      (Fintype.card B : K) * w (y+a) * v y := by
  classical
  simp only [expectation,Finset.sum_mul]
  rw [Finset.sum_comm]
  have he (x : G) :
      (∑ b, w (x+a) * P.val b x * v x * P.val b (-y)) =
        (∑ b, P.val b (x-y)) * w (x+a) * v x := by
    rw [Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    rw [sub_eq_add_neg,P.add]
    ac_rfl
  simp_rw [he]
  rw [Finset.sum_eq_single y]
  · simp
  · intro x _ h
    rw [P.orthogonal (sub_ne_zero.mpr h),zero_mul,zero_mul]
  · exact fun hy => (hy (Finset.mem_univ y)).elim

variable (v w : G → K) (hB : (Fintype.card B : K) ≠ 0)

include hB in
theorem exists_line {a y : G} (hv : v y ≠ 0) (hw : w (y+a) ≠ 0) :
    ∃ b, P.expectation v w a b ≠ 0 := by
  by_contra! hz
  have h := P.inversion v w a y
  simp only [hz,zero_mul,Finset.sum_const_zero] at h
  exact mul_ne_zero (mul_ne_zero hB hw) hv h.symm

/-- A nonzero line expectation makes the ket an eigenvector. -/
def Eigenlines : Prop :=
  ∀ a b, P.expectation v w a b ≠ 0 →
    ∀ x, P.val b x * v x = P.expectation v w a b * v (x+a)

end Characters

/-- A global ratio under translation by u. The multiplier with z is a character. -/
def Ratio (v : G → K) (u : G) : Prop :=
  ∃ (c : K) (f : G → K), c ≠ 0 ∧ (∀ z, f z ≠ 0) ∧
    (∀ z t, f (z+t) = f z * f t) ∧ ∀ z, v (z+u) = c * f z * v z

namespace Characters

variable [Fintype G] [Fintype B] (P : Characters G B K) (v w : G → K)
  (hB : (Fintype.card B : K) ≠ 0) (he : P.Eigenlines v w)

include hB he in
theorem ratio {y u : G} (hw : w y ≠ 0) (hv : v (y+u) ≠ 0) :
    Ratio v u := by
  obtain ⟨b,hb⟩ := P.exists_line v w hB (a := -u) hv (by simpa only [add_neg_cancel_right] using hw)
  let c := P.expectation v w (-u) b / P.val b u
  refine ⟨c,fun z => P.val b (-z),div_ne_zero hb (P.nz _ _),
    fun _ => P.nz _ _,?_,?_⟩
  · intro z t
    simp only [neg_add,P.add]
  · intro z
    apply mul_left_cancel₀ (P.nz b (z+u))
    rw [he _ _ hb,add_neg_cancel_right]
    dsimp only [c]
    rw [P.add,P.neg]
    have hz := P.nz b z
    have hu := P.nz b u
    field_simp

end Characters

/-- A reference entry and the full translation rule on its support. -/
structure Chart (v : G → K) (y : G) : Prop where
  nz : v y ≠ 0
  shift : ∀ u, v (y+u) ≠ 0 → Ratio v u

theorem Characters.chart [Fintype G] [Fintype B] (P : Characters G B K) {v w : G → K}
    (hB : (Fintype.card B : K) ≠ 0) (he : P.Eigenlines v w)
    {y x : G} (hw : w y ≠ 0) (hv : v x ≠ 0) : Chart v y := by
  refine ⟨?_,fun u h => P.ratio v w hB he hw h⟩
  have ht : v (y+(x-y)) ≠ 0 := by rwa [add_sub_cancel]
  obtain ⟨c,f,_,_,_,h⟩ := P.ratio v w hB he hw ht
  intro hz
  exact ht (by rw [h,hz,mul_zero])

namespace Chart

variable {v : G → K} {y : G} (T : Chart v y)

def H : AddSubgroup G where
  carrier := {u | v (y+u) ≠ 0}
  zero_mem' := by simpa only [Set.mem_ofPred_eq,add_zero] using T.nz
  add_mem' := by
    intro u t hu ht
    obtain ⟨c,f,hc,hf,_,h⟩ := T.shift t ht
    change v (y+(u+t)) ≠ 0
    rw [← add_assoc,h]
    exact mul_ne_zero (mul_ne_zero hc (hf _)) hu
  neg_mem' := by
    intro u hu
    obtain ⟨c,f,_,_,_,h⟩ := T.shift u hu
    intro hz
    have h' := h (y+(-u))
    rw [neg_add_cancel_right,hz,mul_zero] at h'
    exact T.nz h'

theorem live_iff (z : G) : v z ≠ 0 ↔ z-y ∈ T.H := by
  change v z ≠ 0 ↔ v (y+(z-y)) ≠ 0
  rw [add_sub_cancel]

def normalized (u : T.H) : K := v (y+u) / v y

theorem normalized_ne (u : T.H) : T.normalized u ≠ 0 :=
  div_ne_zero u.property T.nz

def polar (u t : T.H) : K := T.normalized (u+t) / (T.normalized u * T.normalized t)

theorem polar_character (u : T.H) :
    ∃ f : G → K, (∀ z t, f (z+t) = f z * f t) ∧ ∀ t : T.H, T.polar u t = f t := by
  obtain ⟨c,f,hc,hf,ha,h⟩ := T.shift u u.property
  refine ⟨f,ha,?_⟩
  intro t
  apply (div_eq_iff (mul_ne_zero (T.normalized_ne u) (T.normalized_ne t))).mpr
  unfold normalized
  rw [AddSubgroup.coe_add,add_comm u.val t.val,← add_assoc y,h (y+t),ha,h y]
  have hz := T.nz
  field_simp

def phase : Phase T.H K where
  val := T.normalized
  pair := T.polar
  nz := T.normalized_ne
  zero := by
    change v (y+0) / v y = 1
    rw [add_zero,div_self T.nz]
  shift u t := (mul_div_cancel₀ _ (mul_ne_zero (T.normalized_ne u) (T.normalized_ne t))).symm
  symmetric := by intro u t; rw [polar,polar,add_comm,mul_comm]
  biadd := by
    intro u t z
    obtain ⟨f,ha,h⟩ := T.polar_character u
    rw [h,h,h,AddSubgroup.coe_add,ha]

theorem phase_value (u : T.H) : v (y+u) = v y * T.phase.val u :=
  (mul_div_cancel₀ _ T.nz).symm

variable [Fintype G] [DecidableEq K] {b : ℕ} (hb : Fintype.card G ≤ b)

local instance decidableH : DecidablePred (fun u => u ∈ T.H) :=
  fun u => inferInstanceAs (Decidable (v (y+u) ≠ 0))

def weight : Weight G K b := Weight.coset T.H y (v y) T.phase hb T.nz

theorem weight_val (z : G) : (T.weight hb).val z = v z := by
  change Weight.table T.H y (v y) T.phase z = v z
  by_cases h : z-y ∈ T.H
  · rw [Weight.table_on _ _ _ _ h,← T.phase_value]
    exact congrArg v (add_sub_cancel _ _)
  · have hz := not_ne_iff.mp ((T.live_iff z).not.mpr h)
    simp only [Weight.table,h,↓reduceDIte,hz]

end Chart

end Holant.Quadratic

