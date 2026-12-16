import Holant.ChannelDefect

/-!
# The two alternatives for a defect

The central labels come from the primitive projections for the fixed
algebra. Either a transfer between distinct labels survives one step, or
a corner at a single base atom has a nontrivial transient direction.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


namespace Corners

variable [DecidableEq X] {A : SA X} {P Q H D : Op X}

variable {L : Labels}
namespace Chart
variable (C : Chart A D L)

def central (i : L.Index) := ∑ a : L.Row i, C.P ⟨i,a⟩

theorem central_mem (i : L.Index) : C.central i ∈ A :=
  A.sum_mem fun _ _ => (C.atom _).mem

theorem central_star (i : L.Index) : (C.central i)ᴴ = C.central i := by
  simp only [central, Matrix.conjTranspose_sum, (C.atom _).herm]

theorem central_left (i : L.Index) (a : L.Row i) : C.central i * C.P ⟨i,a⟩ = C.P ⟨i,a⟩ := by
  rw [central,Matrix.sum_mul,Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · exact (C.atom _).idem
  · intro b _ h
    exact C.orth _ _ (by simp [h])

theorem central_right (i : L.Index) (a : L.Row i) : C.P ⟨i,a⟩ * C.central i = C.P ⟨i,a⟩ := by
  simpa only [Matrix.conjTranspose_mul, C.central_star, (C.atom _).herm] using
    congrArg Matrix.conjTranspose (C.central_left i a)

theorem central_projection (i : L.Index) : Projection A (C.central i) := by
  refine ⟨C.central_mem i,C.central_star i,?_⟩
  conv => lhs; arg 2; rw [central]
  simp only [Matrix.mul_sum,C.central_left]
  rfl

theorem central_ne (i : L.Index) : C.central i ≠ 0 := by
  intro hz
  have he := C.central_left i (L.base i)
  rw [hz, Matrix.zero_mul] at he
  exact (C.atom _).ne_zero he.symm

theorem central_total : ∑ i, C.central i = 1 := by
  simpa only [central,Fintype.sum_sigma] using C.total

theorem central_cross {i j : L.Index} (hne : i ≠ j) {B : Op X} (hb : B ∈ A) :
    C.central i * B * C.central j = 0 := by
  simp only [central,Matrix.sum_mul,Matrix.mul_sum]
  exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => C.cross hne hb

theorem central_commute (i : L.Index) {B : Op X} (hb : B ∈ A) :
    C.central i * B = B * C.central i := by
  have hl : C.central i * B = C.central i * B * C.central i := by
    calc
      _ = C.central i * B * (∑ j, C.central j) := by rw [C.central_total,Matrix.mul_one]
      _ = _ := by
        rw [Matrix.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
        exact fun j _ hj => C.central_cross (Ne.symm hj) hb
  have hr : B * C.central i = C.central i * B * C.central i := by
    calc
      _ = (∑ j, C.central j) * B * C.central i := by rw [C.central_total,Matrix.one_mul]
      _ = _ := by
        rw [Matrix.sum_mul,Matrix.sum_mul,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
        exact fun j _ hj => C.central_cross hj hb
  exact hl.trans hr.symm

end Chart
end Corners

variable [DecidableEq X] [DecidableEq Y] {V : K → Matrix X Y ℂ}

theorem S_sq_zero (h : Supported V) {B : Op X} (hb : S V (S V B) = 0) : S V B = 0 := by
  apply (weighted_eq_zero_iff h.target _).mp
  rw [S_selfadjoint h, hb]
  simp [weighted,gamma]

theorem power_kernel (h : Supported V) {B : Op X} (n : ℕ) (hz : (S V)^[n] B = 0) :
    S V B = 0 := by
  induction n with
  | zero =>
    change B = 0 at hz
    rw [hz]
    exact applyK_zero _
  | succ n ih =>
    cases n with
    | zero => exact hz
    | succ n =>
      apply ih
      rw [Function.iterate_succ_apply']
      apply S_sq_zero h
      rwa [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hz

theorem power_left (h : Supported V) {P : Op X} (hp : P ∈ fixed h) (n : ℕ) (B : Op X) :
    (S V)^[n] (P * B) = P * (S V)^[n] B := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact S_mul_left h hp _

theorem power_right (h : Supported V) {P : Op X} (hp : P ∈ fixed h) (n : ℕ) (B : Op X) :
    (S V)^[n] (B * P) = (S V)^[n] B * P := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact S_mul_right h hp _

namespace Corners.Chart
variable {L : Labels} {h : Supported V} (C : Chart (fixed h) (sigma V) L)

def Crosses : Prop := ∃ i j : L.Index, i ≠ j ∧ ∃ B : Op X,
    C.central i * S V B * C.central j ≠ 0

def Transient (i : L.Index) : Prop :=
  ∃ B : Op X, C.P (L.anchor i) * S V (S V B) * C.P (L.anchor i) ≠
    C.P (L.anchor i) * S V B * C.P (L.anchor i)

theorem transient_unit (i : L.Index) (ht : ¬C.Transient i) (a b : L.Row i) (B : Op X) :
    C.P ⟨i,a⟩ * S V (S V B) * C.P ⟨i,b⟩ = C.P ⟨i,a⟩ * S V B * C.P ⟨i,b⟩ := by
  let U := C.W ⟨i,a⟩
  let W := C.W ⟨i,b⟩
  have hu : Leg (fixed h) (C.P ⟨i,a⟩) (C.P (L.anchor i)) U := C.leg _
  have hw : Leg (fixed h) (C.P ⟨i,b⟩) (C.P (L.anchor i)) W := C.leg _
  have hu' := hu.reverse (C.atom _).toProjection (C.atom _).toProjection
  have h1 : S V Uᴴ = Uᴴ := hu'.mem
  have h2 : S V W = W := hw.mem
  have ht' (Z : Op X) :
      C.P (L.anchor i) * (Uᴴ * Z * W) * C.P (L.anchor i) = Uᴴ * Z * W := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu'.left,Matrix.mul_assoc _ W,hw.right]
  unfold Transient at ht
  push Not at ht
  have he := ht (Uᴴ * B * W)
  simp only [S_mul_right h h2, S_mul_left h h1, ht'] at he
  have hf := congrArg (fun Z : Op X => U * Z * Wᴴ) he
  simpa only [← Matrix.mul_assoc, hu.target,
    show ∀ Z : Op X, Z * W * Wᴴ = Z * C.P ⟨i,b⟩ from
      fun Z => by rw [Matrix.mul_assoc,hw.target]] using hf

theorem alternatives (hf : ¬IsProjection V) : C.Crosses ∨ ∃ i, C.Transient i := by
  by_contra! hn
  obtain ⟨hc,ht⟩ := hn
  unfold Crosses at hc
  push Not at hc
  apply hf
  intro B
  have he (i j : L.Index) : C.central i * S V (S V B) * C.central j =
      C.central i * S V B * C.central j := by
    by_cases hij : i = j
    · subst j
      simp only [central,Matrix.sum_mul,Matrix.mul_sum]
      exact Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => C.transient_unit i (ht i) _ _ B
    rw [hc i j hij, hc i j hij]
  have hex (Z : Op X) : Z = ∑ j, ∑ i, C.central i * Z * C.central j := by
    simp only [← Matrix.sum_mul, ← Matrix.mul_sum, C.central_total, Matrix.one_mul, Matrix.mul_one]
  exact (hex _).trans ((Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => he i j).trans (hex _).symm)

end Corners.Chart
end Holant.Channel