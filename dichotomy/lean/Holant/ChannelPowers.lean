import Holant.ChannelProjectors
import Holant.ClassicalDeformation
import Holant.Regular
import Holant.Words

/-!
# Simultaneous interpolation of positive matrix powers

A positive matrix may be singular. At exponent zero we take the support
projection, and at every real exponent we keep the whole kernel at zero.
Multiplicativity on the distinct nonzero spectral values transfers polynomial
identities. This is membership in the unscaled hull of positive integer
powers, so the short-word result applies at every simultaneous degree.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


open Gauge Corners Interpolation

variable [DecidableEq X]

/-- Multiplicative on the nonnegative half-line, extended multiplicatively
to all complex arguments by the norm. Zero always maps to zero. -/
def powerSpecialization (t : ℝ) : ℂ →*₀ ℂ where
  toFun z := if z = 0 then 0 else (‖z‖ ^ t : ℝ)
  map_zero' := by simp
  map_one' := by simp
  map_mul' := by
    intro x y
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp [hx,hy,Real.mul_rpow (norm_nonneg x) (norm_nonneg y)]

theorem powerSpecialization_real (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    powerSpecialization t (r : ℂ) = if r = 0 then (0 : ℂ) else (r ^ t : ℝ) := by
  simp [powerSpecialization,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]

def positivePowers (R : Op X) : Set (X × X → ℂ) :=
  Set.range (fun n : ℕ => pack (R ^ (n + 1)))

theorem rotate_regular (U : Rot X) (p : X × X) :
    Regular (fun x => pack (rotateDiagonal U x) p) := by
  change Regular (fun x => rotateDiagonal U x p.1 p.2)
  have he (x : X → ℂ) : rotateDiagonal U x p.1 p.2 =
      ∑ i, U.val p.1 i * x i * star (U.val p.2 i) := by
    rw [rotateDiagonal,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
  simp only [he]
  exact Regular.sum fun i => ((Regular.const _).mul (Regular.var i)).mul (Regular.const _)

theorem spectral_hull (U : Rot X) (p : X → ℂ) (ψ : ℂ →*₀ ℂ) :
    pack (rotateDiagonal U (ψ ∘ p)) ∈ hull (positivePowers (rotateDiagonal U p)) := by
  let S : Set (X → ℂ) := Set.range (fun n : ℕ => fun i => p i ^ (n+1))
  have hm : ψ ∘ p ∈ hull S := by
    intro P hP
    apply ClassicalSum.powerClosure_of_multiplicative (RingHom.id ℂ) Function.injective_id p ψ P
    intro n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact hP _ ⟨m,rfl⟩
  refine hull_substitution (f := fun x => pack (rotateDiagonal U x)) (rotate_regular U) ?_ hm
  rintro _ ⟨m,rfl⟩
  apply subset_hull
  refine ⟨m,?_⟩
  dsimp only [rotateDiagonal]
  rw [← map_pow,Matrix.diagonal_pow]
  rfl

variable {R : Op X}

/-- Supported spectral power, including zero and negative exponents. -/
def powerAt (h : R.PosSemidef) (t : ℝ) : Op X :=
  rotateDiagonal h.isHermitian.eigenvectorUnitary
    (fun i => if h.isHermitian.eigenvalues i = 0 then 0
      else (h.isHermitian.eigenvalues i ^ t : ℝ))

theorem powerAt_hull (h : R.PosSemidef) (t : ℝ) :
    pack (powerAt h t) ∈ hull (positivePowers R) := by
  let p : X → ℂ := fun i => h.isHermitian.eigenvalues i
  have he : rotateDiagonal h.isHermitian.eigenvectorUnitary p = R :=
    h.isHermitian.spectral_theorem.symm
  have hm := spectral_hull h.isHermitian.eigenvectorUnitary p (powerSpecialization t)
  rw [he] at hm
  have hψ : powerSpecialization t ∘ p = fun i => if h.isHermitian.eigenvalues i = 0
      then (0 : ℂ) else (h.isHermitian.eigenvalues i ^ t : ℝ) :=
    funext fun i => powerSpecialization_real t (h.eigenvalues_nonneg i)
  rw [hψ] at hm
  exact hm

theorem hull_subset_cone {I : Type} (S : Set (I → ℂ)) : hull S ⊆ cone S :=
  hull_mono fun x hx => ⟨1,x,hx,one_smul ℂ x⟩

theorem powerAt_cone (h : R.PosSemidef) (t : ℝ) :
    pack (powerAt h t) ∈ cone (positivePowers R) :=
  hull_subset_cone _ (powerAt_hull h t)

theorem powerAt_one (h : R.PosSemidef) : powerAt h 1 = R := by
  refine Eq.trans ?_ h.isHermitian.spectral_theorem.symm
  change powerAt h 1 = rotateDiagonal h.isHermitian.eigenvectorUnitary
    (fun i => (h.isHermitian.eigenvalues i : ℂ))
  unfold powerAt
  apply congrArg (rotateDiagonal _)
  funext i
  split <;> simp_all

theorem powerAt_mul (h : R.PosSemidef) (s t : ℝ) :
    powerAt h s * powerAt h t = powerAt h (s+t) := by
  unfold powerAt
  rw [rotateDiagonal_mul]
  apply congrArg (rotateDiagonal _)
  funext i
  by_cases hz : h.isHermitian.eigenvalues i = 0
  · simp [hz]
  have hp := lt_of_le_of_ne (h.eigenvalues_nonneg i) (Ne.symm hz)
  simp [hz,Real.rpow_add hp]

theorem powerAt_pos (h : R.PosSemidef) (t : ℝ) : (powerAt h t).PosSemidef := by
  unfold powerAt rotateDiagonal
  rw [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro i
  split
  · exact le_rfl
  · exact Complex.nonneg_iff.mpr ⟨Real.rpow_nonneg (h.eigenvalues_nonneg i) t,rfl⟩

theorem powerAt_root (h : R.PosSemidef) : powerAt h (1/2) = root R := by
  symm
  apply (CFC.sqrt_eq_iff _ _ h.nonneg (powerAt_pos h (1/2)).nonneg).mpr
  rw [powerAt_mul,show (1 : ℝ)/2 + 1/2 = 1 by norm_num,powerAt_one]

/-- Algebraic support certificate. Orthogonality plus these range and kernel
conditions determines the support uniquely. -/
structure SupportOf (R P : Op X) : Prop where
  hermitian : Pᴴ = P
  fixed : P * R = R
  kernel : ∀ B : Op X, R * B = 0 → P * B = 0

theorem powerAt_support (h : R.PosSemidef) : SupportOf R (powerAt h 0) := by
  refine ⟨(powerAt_pos h 0).isHermitian.eq,?_,?_⟩
  · calc
      _ = powerAt h 0 * powerAt h 1 := by rw [powerAt_one]
      _ = R := by rw [powerAt_mul,zero_add,powerAt_one]
  · intro B hb
    have he : powerAt h 0 = powerAt h (-1) * R := by
      calc
        _ = powerAt h (-1) * powerAt h 1 := by rw [powerAt_mul,neg_add_cancel]
        _ = _ := by rw [powerAt_one]
    rw [he,Matrix.mul_assoc,hb,Matrix.mul_zero]

theorem SupportOf.absorb {P Q : Op X} (h : R.PosSemidef) (hp : SupportOf R P)
    (hq : SupportOf R Q) : P * Q = P := by
  have hr : R * Q = R := by
    simpa only [Matrix.conjTranspose_mul,hq.hermitian,h.isHermitian.eq] using
      congrArg Matrix.conjTranspose hq.fixed
  have he := hp.kernel (Q - 1) (by rw [Matrix.mul_sub,hr,Matrix.mul_one,sub_self])
  rwa [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at he

theorem SupportOf.unique {P Q : Op X} (h : R.PosSemidef) (hp : SupportOf R P)
    (hq : SupportOf R Q) : P = Q := by
  have he := congrArg Matrix.conjTranspose (hq.absorb h hp)
  rw [Matrix.conjTranspose_mul,hq.hermitian,hp.hermitian,hp.absorb h hq] at he
  exact he

theorem SupportOf.eq_powerAt {P : Op X} (h : R.PosSemidef) (hp : SupportOf R P) :
    P = powerAt h 0 := hp.unique h (powerAt_support h)

theorem SupportOf.mem_hull {P : Op X} (h : R.PosSemidef) (hp : SupportOf R P) :
    pack P ∈ hull (positivePowers R) := by
  rw [hp.eq_powerAt h]
  exact powerAt_hull h 0

theorem SupportOf.mem_cone {P : Op X} (h : R.PosSemidef) (hp : SupportOf R P) :
    pack P ∈ cone (positivePowers R) := hull_subset_cone _ (hp.mem_hull h)

/-- One matrix multiplication on packed matrices. Starting at R rather
than I keeps every positive word zero on the kernel. -/
def stepPower (R : Op X) (_ : Unit) (i j : X × X) : ℂ :=
  if j.2 = i.2 then R i.1 j.1 else 0

theorem run_stepPower (R : Op X) (w : List Unit) :
    Interpolation.run (stepPower R) (pack R) w = pack (R ^ (w.length + 1)) := by
  induction w with
  | nil => simp [Interpolation.run]
  | cons a w ih =>
    rw [Interpolation.run,ih,List.length_cons,pow_succ' R (w.length + 1)]
    funext i
    change (∑ j : X × X, stepPower R a i j * (R ^ (w.length+1)) j.1 j.2) = (R * _) i.1 i.2
    simp [stepPower,Fintype.sum_prod_type,ite_mul,Matrix.mul_apply]

theorem stepPower_range (R : Op X) :
    Set.range (Interpolation.run (stepPower R) (pack R)) = positivePowers R := by
  ext x
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w.length,(run_stepPower _ _).symm⟩
  · rintro ⟨m,rfl⟩
    exact ⟨List.replicate m (),by rw [run_stepPower,List.length_replicate]⟩

/-- A bounded common family of ordinary positive powers suffices for every
simultaneous occurrence count n, including singular inputs. -/
theorem powerAt_simultaneous (h : R.PosSemidef) (n : ℕ) :
    ∃ s : Finset (List Unit), s.card ≤ (n+1)^Fintype.card (X × X) ∧
      (∀ w ∈ s, w.length ≤ (n+1)^Fintype.card (X × X)) ∧
      ∀ t : ℝ, ∃ c : s → ℂ, ∀ f : Module.Dual ℂ ((Fin n → X × X) → ℂ),
        f (Interpolation.power n (pack (powerAt h t))) =
          ∑ i : s, c i * f (Interpolation.power n (pack (R ^ (i.val.length + 1)))) := by
  obtain ⟨s,hs,hl,hw⟩ := simultaneous (stepPower R) (pack R) n
  refine ⟨s,hs,hl,fun t => ?_⟩
  rw [stepPower_range] at hw
  obtain ⟨c,hc⟩ := hw _ (powerAt_cone h t)
  exact ⟨c,by simpa only [run_stepPower] using hc⟩

theorem powerAt_zero {R : Op X} (h : R.PosDef) : powerAt h.posSemidef 0 = 1 := by
  refine (powerAt_support h.posSemidef).unique h.posSemidef ⟨Matrix.conjTranspose_one,
    Matrix.one_mul _,fun B hb => ?_⟩
  rw [Matrix.one_mul]
  apply h.isUnit.mul_right_inj.mp
  rw [hb,Matrix.mul_zero]

theorem powerAt_inv_root {R : Op X} (h : R.PosDef) : powerAt h.posSemidef (-(1/2)) = (root R)⁻¹ := by
  apply (root_pd h).isUnit.mul_right_inj.mp
  rw [Matrix.mul_nonsing_inv _ (root_det h),← powerAt_root h.posSemidef, powerAt_mul,
    add_neg_cancel,powerAt_zero h]

end Holant.Channel