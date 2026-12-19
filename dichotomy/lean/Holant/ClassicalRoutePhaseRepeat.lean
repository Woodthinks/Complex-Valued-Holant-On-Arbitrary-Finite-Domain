import Holant.ClassicalRoutePhaseHistory
import Holant.ClassicalRouteCentralReference

/-! Repeat an original and corrected walk together. After the alphabet
factorial, the original transfer commutes with all phases at its cut. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed Holant.Channel.Filtration.Local
open Slot.Toral
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection} {A : W.Diagonal r}
  {f g : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {x y z : W.Point} {M T : Matrix (SpaceAt x) (SpaceAt y) ℂ} {n : ℕ}
  {P Q : ∀ x : W.Point, Op (SpaceAt x)}

omit [DecidableEq D] in
theorem PhaseHistory.append {B E : Matrix (SpaceAt y) (SpaceAt z) ℂ} {m : ℕ}
    (h : PhaseHistory W f g P Q x y M T n) (u : PhaseHistory W f g P Q y z B E m) :
    PhaseHistory W f g P Q x z (M*B) (T*E) (n+m) := by
  induction u with
  | start => simpa only [Matrix.mul_one,Nat.add_zero] using h
  | next _ old new hc he ih =>
    simpa only [← Matrix.mul_assoc,← Nat.add_assoc] using ih.next old new hc he

omit [DecidableEq D] in
theorem PhaseHistory.power {M T : Op (SpaceAt x)} (h : PhaseHistory W f g P Q x x M T n) (m : ℕ) :
    PhaseHistory W f g P Q x x (M^m) (T^m) (n*m) := by
  induction m with
  | zero => simpa only [pow_zero,Nat.mul_zero] using PhaseHistory.start (W := W) (f := f) (g := g) (P := P) (Q := Q) x
  | succ m ih => rw [pow_succ,pow_succ,Nat.mul_succ]; exact ih.append h

omit [DecidableEq D] in
theorem commute_phase_of_tags {M : Op (SpaceAt x)}
    (hM : ∀ i j, routeFrame A M i j ≠ 0 → tag A x i = tag A x j)
    {p : SpaceAt x → ℝ} (hp : p ∈ weightSpace A x) :
    Commute M (angleGate (coordinates A x) p) := by
  let U := (coordinates A x).val
  let B := Matrix.diagonal (angleUnit ∘ p)
  have h : routeFrame A M * B = B * routeFrame A M := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases he : routeFrame A M i j = 0
    · rw [he,mul_zero,zero_mul]
    change routeFrame A M i j * angleUnit (p j) = angleUnit (p i) * routeFrame A M i j
    rw [(tag_iff A x i j).mp (hM i j he) p hp,mul_comm]
  have e := congrArg (fun T => U*T*Uᴴ) h
  change M * (U*B*Uᴴ) = (U*B*Uᴴ) * M
  simp only [routeFrame,Matrix.mul_assoc] at e ⊢
  rw [← Matrix.mul_assoc U Uᴴ,rot_right,Matrix.one_mul,Matrix.mul_one] at e
  exact e

theorem Travel.power_commutes_phases (H : Pauli.Physical S) (w u : ∀ v, Directions (r.localDirections v))
    (ha : W.Dual r A) {M : Op (SpaceAt x)} (h : W.Travel (r.updated w u) x x M)
    (hf : W.Flat (r.updated w u)) {p : SpaceAt x → ℝ} (hp : p ∈ weightSpace A x) :
    Commute (M ^ (Fintype.card D).factorial) (angleGate (coordinates A x) p) := by
  refine commute_phase_of_tags (A := A) (fun i j hne => ?_) hp
  rw [routeFrame_pow] at hne
  exact h.power_fixes_marks H w u ha hf i j hne

end Holant.Pauli.Sites.Selection
