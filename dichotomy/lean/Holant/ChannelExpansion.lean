import Holant.ChannelLabelRegister

/-!
# Ambient coordinates for a compressed channel

Rectangular isometries are only used to describe the support. Singular
matrix powers intertwine along these maps. Consequently the normalized
transfer in the ambient space uses only the original coefficients and
supported inverse square roots of the two partial traces.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


open Gauge Corners Interpolation

def expand (A : Matrix X Z ℂ) (D : Op Z) : Op X := A * D * Aᴴ

omit [Fintype X] in
theorem expand_star (A : Matrix X Z ℂ) (D : Op Z) : (expand A D)ᴴ = expand A Dᴴ := by
  simp only [expand,Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

omit [Fintype X] in
theorem expand_sum (A : Matrix X Z ℂ) (T : K → Op Z) :
    expand A (∑ i, T i) = ∑ i, expand A (T i) := by
  simp only [expand,Matrix.mul_sum,Matrix.sum_mul]

omit [Fintype X] in
theorem expand_scalar (A : Matrix X Z ℂ) (D : Op Z) (c : ℂ) :
    expand A (c • D) = c • expand A D := by
  rw [expand,Matrix.mul_smul,Matrix.smul_mul,expand]

omit [Fintype X] in
theorem expand_comp (A : Matrix X Z ℂ) (B : Matrix Z L ℂ) (D : Op L) :
    expand A (expand B D) = expand (A * B) D := by
  simp only [expand,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem expand_pos (A : Matrix X Z ℂ) {D : Op Z} (hd : D.PosSemidef) :
    (expand A D).PosSemidef := hd.mul_mul_conjTranspose_same A

variable [DecidableEq Z] {A : Matrix X Z ℂ}

theorem expand_mul (h : Aᴴ * A = 1) (D E : Op Z) :
    expand A D * expand A E = expand A (D * E) := by
  simp only [expand,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Aᴴ A _, h, Matrix.one_mul]

theorem expand_pull (h : Aᴴ * A = 1) (D : Op Z) : expand Aᴴ (expand A D) = D := by
  rw [expand_comp,h,expand,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]

theorem expand_trace (h : Aᴴ * A = 1) (D : Op Z) : trace (expand A D) = trace D := by
  rw [expand,Matrix.trace_mul_comm,← Matrix.mul_assoc,h,Matrix.one_mul]

variable [DecidableEq X]

theorem expand_pow (h : Aᴴ * A = 1) (D : Op Z) (n : ℕ) :
    expand A D ^ (n+1) = expand A (D ^ (n+1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,expand_mul h,← pow_succ]

theorem rotated_intertwine (U : Rot X) (W : Rot Z) (p : X → ℂ) (q : Z → ℂ)
    (f : ℂ → ℂ) (ha : rotateDiagonal U p * A = A * rotateDiagonal W q) :
    rotateDiagonal U (f ∘ p) * A = A * rotateDiagonal W (f ∘ q) := by
  have hu : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hw : W.valᴴ * W.val = 1 := Matrix.mem_unitaryGroup_iff'.mp W.property
  have hu' : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have hw' : W.val * W.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp W.property
  have hi : diagonal p * (U.valᴴ * A * W.val) = (U.valᴴ * A * W.val) * diagonal q := by
    have he := congrArg (fun M : Matrix X Z ℂ => U.valᴴ * M * W.val) ha
    simp only [rotateDiagonal,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,
      Matrix.mul_assoc,hw, Matrix.mul_one] at he
    rw [← Matrix.mul_assoc U.valᴴ U.val,hu,Matrix.one_mul] at he
    simpa only [Matrix.mul_assoc] using he
  have hj : diagonal (f ∘ p) * (U.valᴴ * A * W.val) =
      (U.valᴴ * A * W.val) * diagonal (f ∘ q) := by
    ext i j
    have he := congrArg (fun M : Matrix X Z ℂ => M i j) hi
    simp only [Matrix.diagonal_mul,Matrix.mul_diagonal,Function.comp_apply] at he ⊢
    by_cases h : (U.valᴴ * A * W.val) i j = 0
    · simp [h]
    have hp : p i = q j := mul_right_cancel₀ h (he.trans (mul_comm _ _))
    rw [hp,mul_comm]
  have he := congrArg (fun M : Matrix X Z ℂ => U.val * M * W.valᴴ) hj
  simp only [Matrix.mul_assoc,hw',Matrix.mul_one] at he
  rw [← Matrix.mul_assoc U.val U.valᴴ,hu',Matrix.one_mul] at he
  simpa only [rotateDiagonal,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,
    Matrix.mul_assoc] using he

theorem powerAt_intertwine {M : Op X} {D : Op Z} (hm : M.PosSemidef) (hd : D.PosSemidef)
    (ha : M * A = A * D) (t : ℝ) : powerAt hm t * A = A * powerAt hd t := by
  let p : X → ℂ := fun i => hm.isHermitian.eigenvalues i
  let q : Z → ℂ := fun i => hd.isHermitian.eigenvalues i
  have he := rotated_intertwine hm.isHermitian.eigenvectorUnitary hd.isHermitian.eigenvectorUnitary
    p q (powerSpecialization t) (A := A) (by
      rw [show rotateDiagonal hm.isHermitian.eigenvectorUnitary p = M from
        hm.isHermitian.spectral_theorem.symm,show rotateDiagonal hd.isHermitian.eigenvectorUnitary q = D
          from hd.isHermitian.spectral_theorem.symm,ha])
  rw [show powerSpecialization t ∘ p = fun i => if hm.isHermitian.eigenvalues i = 0 then (0 : ℂ)
      else (hm.isHermitian.eigenvalues i ^ t : ℝ) from
    funext fun i => powerSpecialization_real t (hm.eigenvalues_nonneg i),
    show powerSpecialization t ∘ q = fun i => if hd.isHermitian.eigenvalues i = 0 then (0 : ℂ)
      else (hd.isHermitian.eigenvalues i ^ t : ℝ) from
    funext fun i => powerSpecialization_real t (hd.eigenvalues_nonneg i)] at he
  exact he

theorem powerAt_expand {M : Op X} {D : Op Z} (hm : M.PosSemidef) (hd : D.PosSemidef)
    (h : Aᴴ * A = 1) (he : expand A D = M) (t : ℝ) :
    powerAt hm t = expand A (powerAt hd t) := by
  have hi : M * A = A * D := by rw [← he,expand,Matrix.mul_assoc (A * D),h,Matrix.mul_one]
  have hj : M * (A * Aᴴ) = M := by rw [← Matrix.mul_assoc,hi,← he]; rfl
  have hk : powerAt hm t = powerAt hm (t-1) * M := by
    calc
      _ = powerAt hm (t-1) * powerAt hm 1 := by rw [powerAt_mul,sub_add_cancel]
      _ = _ := by rw [powerAt_one]
  rw [expand,← powerAt_intertwine hm hd hi,Matrix.mul_assoc (powerAt hm t),hk,
    Matrix.mul_assoc,hj]

theorem root_expand {D : Op Z} (hd : D.PosSemidef) (h : Aᴴ * A = 1) :
    root (expand A D) = expand A (root D) := by
  rw [← powerAt_root (expand_pos A hd), powerAt_expand _ hd h rfl, powerAt_root]

variable [DecidableEq Y] [DecidableEq L]

omit [DecidableEq X] in
theorem sigma_pos (V : K → Matrix X Y ℂ) : (sigma V).PosSemidef :=
  applyK_pos V Matrix.PosSemidef.one

def normalizer (V : K → Matrix X Y ℂ) := powerAt (sigma_pos V) (-(1/2))

theorem normalizer_hull (V : K → Matrix X Y ℂ) :
    pack (normalizer V) ∈ hull (positivePowers (sigma V)) := powerAt_hull _ _

theorem normalizer_star (V : K → Matrix X Y ℂ) : (normalizer V)ᴴ = normalizer V :=
  (powerAt_pos _ _).isHermitian.eq

def ambientPhi (V : K → Matrix X Y ℂ) (D : Op Y) : Op X :=
  normalizer V * applyK V D * normalizer V

def ambientS (V : K → Matrix X Y ℂ) (D : Op X) : Op X := ambientPhi V (ambientPhi (adj V) D)

namespace Compression
variable {B : Matrix Y L ℂ} {V : K → Matrix X Y ℂ} {W : K → Matrix Z L ℂ}

theorem normalizer_eq (c : Compression V W A B) :
    normalizer V = expand A ((root (sigma W))⁻¹) := by
  rw [normalizer,powerAt_expand _ c.active.target.posSemidef c.first c.left_state,
    powerAt_inv_root c.active.target]

omit [DecidableEq X] [DecidableEq Y] in
theorem apply_eq (c : Compression V W A B) (D : Op Y) :
    applyK V D = expand A (applyK W (expand Bᴴ D)) := by
  rw [← c.restore,embed_applyK,expand,expand,Matrix.conjTranspose_conjTranspose]

theorem phi_eq (c : Compression V W A B) (D : Op Y) :
    ambientPhi V D = expand A (phi W (expand Bᴴ D)) := by
  rw [ambientPhi,c.normalizer_eq,c.apply_eq,expand_mul c.first,expand_mul c.first,Channel.phi_eq]
  rfl

theorem round_trip (c : Compression V W A B) (D : Op X) :
    ambientS V D = expand A (S W (expand Aᴴ D)) := by
  rw [ambientS,c.phi_eq,c.adjoint.phi_eq,expand_pull c.second,S_eq]

end Compression
end Holant.Channel