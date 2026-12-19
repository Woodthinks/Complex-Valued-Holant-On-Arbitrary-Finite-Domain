import Holant.ClassicalRoutePassageCoefficients

/-! An actual path can be cut at any visit. A segment of exactly one
period reads the fixed cut display, and rotating a closed path preserves
its projective power equation. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed
open Holant.Pauli.Route Slot.Toral
open scoped Classical ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {he : ∀ p, N.e p = Equiv.refl D}

omit [DecidableEq D] in
theorem CountedTravel.split_at {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ} {m n : ℕ}
    (g : CountedTravel W f x y M (m+n)) :
    ∃ z U T, CountedTravel W f x z U m ∧ CountedTravel W f z y T n ∧ M = U*T := by
  induction n generalizing y M with
  | zero => exact ⟨y,M,1,g,.start y,(Matrix.mul_one _).symm⟩
  | succ n ih =>
    cases g with
    | next s t =>
      obtain ⟨z,U,T,hU,hT,rfl⟩ := ih s
      exact ⟨z,U,_,hU,hT.next t,Matrix.mul_assoc _ _ _⟩

theorem CountedTravel.one_period (H : Pauli.Physical S) (hf : W.Flat f)
    (hs : ∀ p, SupportOf (marginal I (fun _ => D) f p) (N.active p)) {x : W.Formal}
    {i j : Labels x} {M : Matrix (SpaceAt (pointAt x i)) (SpaceAt (pointAt x j)) ℂ}
    (s : Schedule W he x x) (g : CountedTravel W f (pointAt x i) (pointAt x j) M s.size)
    (hu : ¬ W.hit f (pointAt x i)) (hword : s.follows (Unregistered.trace hf hs ⟨pointAt x i,hu⟩) 0) :
    (s.rows H hf).relation i j (W.liftMap M) := by
  obtain ⟨p,hp,hp',h⟩ := (g.on_trace (he := he) H hf hs hu).resolve_left
    (by rintro ⟨h,_⟩; exact s.size_pos.ne' h)
  rw [← p.same_word H hf s hp hp' hword]
  exact h

theorem exchange_rectangular {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (A : Matrix X Y ℂ) (B : Matrix Y X ℂ) (n : ℕ) : (A*B)^n * A = A * (B*A)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ' (B*A),Matrix.mul_assoc,ih]
    simp only [Matrix.mul_assoc]

theorem scalar_power_rotate {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Nonempty X] {A : Matrix X Y ℂ} {B : Matrix Y X ℂ} (hA : Proportional A) {n : ℕ}
    {c : ℂ} (h : (B*A)^n = c • (1 : Op Y)) : (A*B)^n = c • (1 : Op X) := by
  have e := exchange_rectangular A B n
  rw [h,Matrix.mul_smul,Matrix.mul_one] at e
  have e' := congrArg (fun T : Matrix X Y ℂ => T * Aᴴ) e
  simp only [Matrix.mul_assoc,Matrix.smul_mul,hA.factor.2.1,Matrix.mul_smul,Matrix.mul_one] at e'
  rw [smul_comm c (normFactor A)] at e'
  exact smul_right_injective _ hA.factor.1.ne' e'

end Holant.Pauli.Sites.Selection
