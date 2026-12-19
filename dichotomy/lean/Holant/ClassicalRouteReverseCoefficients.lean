import Holant.ClassicalRouteStream
import Holant.ChannelFlagWalkFlip

/-! Reversing the orientation of a pure loop preserves its projective
order. The reversed coefficients are the transposed coefficients in
the dual endpoints of the original physical wires. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {x y x' y' : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}

theorem Wire.delta (g : W.Wire x y M) (i : SpaceAt x) (j : SpaceAt y) :
    M i j = if HEq i j then 1 else 0 := by
  have e {a : N.Sources} {P : N.Profile a.val} {Q : N.Profile (N.σ a.val)}
      (h : Q = P.reverse (t := a)) (b : P.Point) (i : P.Fiber b) (j : Q.Fiber (Profile.flip a h b)) :
      Profile.wire a h b i j = if HEq i j then 1 else 0 := by
    subst Q
    let U : Op (P.Fiber b) := 1
    let j' : P.Fiber b := j
    change U i j' = if HEq i j' then 1 else 0
    rw [show U i j' = if i = j' then 1 else 0 from Matrix.one_apply,heq_iff_eq]
    by_cases h : i = j'
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h]
  cases g with
  | forward a b => exact e (W.dual a) b i j
  | backward a b => simpa only [Matrix.transpose_apply,heq_comm] using e (W.dual a) b j i

theorem Wire.same_map {T : Matrix (SpaceAt x) (SpaceAt y) ℂ} (g : W.Wire x y M) (t : W.Wire x y T) :
    M = T := Matrix.ext fun i j => (g.delta i j).trans (t.delta i j).symm

theorem Wire.mul_transpose (g : W.Wire x y M) : M * Mᵀ = 1 ∧ Mᵀ * M = 1 := by
  have hr {a : N.Sources} {P : N.Profile a.val} {Q : N.Profile (N.σ a.val)}
      (h : Q = P.reverse (t := a)) (b : P.Point) :
      let M := Profile.wire a h b
      M * Mᵀ = 1 ∧ Mᵀ * M = 1 := by
    subst Q
    let U : Op (P.Fiber b) := 1
    change U * Uᵀ = (1 : Op (P.Fiber b)) ∧ Uᵀ * U = (1 : Op (P.Fiber b))
    simp only [U,Matrix.transpose_one,Matrix.one_mul,and_self]
  cases g with
  | forward a b => exact hr (W.dual a) b
  | backward a b => rw [Matrix.transpose_transpose]; exact (hr (W.dual a) b).symm

theorem Leap.reverse_coefficients (g : W.Leap f x y M)
    {U : Matrix (SpaceAt x) (SpaceAt x') ℂ} {V : Matrix (SpaceAt y) (SpaceAt y') ℂ}
    (hu : W.Wire x x' U) (hv : W.Wire y y' V) :
    W.Leap f y' x' (Vᵀ * Mᵀ * U) := by
  cases g with
  | @pair a b c h i j hb Q y T e =>
    have he := hv.unique e.reverse
    subst y'
    have he := hv.same_map e.reverse
    subst V
    obtain ⟨P,hP⟩ := Change.Paired.reverse_step Q
    let A : Matrix (SpaceAt (W.point a b i)) (SpaceAt (W.point a b j)) ℂ := Q.W
    let B : Matrix (SpaceAt (W.point a b j)) (SpaceAt (W.point a b i)) ℂ := P.W
    have hr : W.Leap f (W.point a b j) x' (B*U) := Leap.pair a b c h j i hb.flip P hu
    have heq : B*U = Tᵀᵀ * (A * T)ᵀ * U := by
      change B = Aᵀ at hP
      rw [hP,Matrix.transpose_transpose,Matrix.transpose_mul,← Matrix.mul_assoc,
        e.mul_transpose.1,Matrix.one_mul]
    exact heq ▸ hr

theorem CountedTravel.reverse_coefficients {n : ℕ} (g : CountedTravel W f x y M n)
    {U : Matrix (SpaceAt x) (SpaceAt x') ℂ} {V : Matrix (SpaceAt y) (SpaceAt y') ℂ}
    (hu : W.Wire x x' U) (hv : W.Wire y y' V) :
    CountedTravel W f y' x' (Vᵀ * Mᵀ * U) n := by
  induction g generalizing x' y' with
  | start =>
    have he := hu.unique hv
    subst y'
    have he := hv.same_map hu
    subst V
    rw [Matrix.transpose_one,Matrix.mul_one,hu.mul_transpose.2]
    exact .start _
  | @next y z M T n g t ih =>
    obtain ⟨L,hL⟩ := to_peer y
    have h := (ih hu hL).prepend (t.reverse_coefficients hL hv)
    simp only [Matrix.mul_assoc] at h ⊢
    rw [← Matrix.mul_assoc L Lᵀ, hL.mul_transpose.1,Matrix.one_mul] at h
    simpa only [Matrix.transpose_mul,Matrix.mul_assoc] using h

theorem Wire.reverse_scalar_power {M : Op (SpaceAt x)}
    {U : Matrix (SpaceAt x) (SpaceAt y) ℂ} (h : W.Wire x y U) (n : ℕ) (c : ℂ) :
    (Uᵀ * Mᵀ * U)^n = c • 1 ↔ M^n = c • 1 := by
  have hp (n : ℕ) : (Uᵀ * Mᵀ * U)^n = Uᵀ * (Mᵀ)^n * U := by
    induction n with
    | zero => rw [pow_zero,pow_zero,Matrix.mul_one,h.mul_transpose.2]
    | succ n ih =>
      rw [pow_succ,ih,pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᵀ,h.mul_transpose.1,Matrix.one_mul]
  rw [hp,← Matrix.transpose_pow]
  constructor
  · intro e
    have e' := congrArg (fun A : Op (SpaceAt y) => U * A * Uᵀ) e
    simp only [Matrix.mul_assoc] at e'
    rw [← Matrix.mul_assoc U Uᵀ,h.mul_transpose.1,Matrix.one_mul] at e'
    simp only [Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,h.mul_transpose.1] at e'
    simpa only [Matrix.transpose_transpose,Matrix.transpose_smul,Matrix.transpose_one] using
      congrArg Matrix.transpose e'
  intro e
  rw [e,Matrix.transpose_smul,Matrix.transpose_one,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    h.mul_transpose.2]

end Holant.Pauli.Sites.Selection
