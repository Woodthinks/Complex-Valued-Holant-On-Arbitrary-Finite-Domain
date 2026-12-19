import Holant.ClassicalRouteUnitaryReference
import Holant.ClassicalRouteToralTravel
import Holant.ClassicalRouteCentralSlot

/-! The alphabet factorial makes the actual unitary return commute with
the full toral directions on its physical edge. All slot coefficients
retain the same exponent and nonzero block scalars. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace Holant.Pauli.Route

open Matrix Holant.Channel Conditional
open scoped Classical

variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] {P A : J → Op X} {z : J → ℂ}

theorem block_power (hP : Sectors P) (ha : ∀ j, P j * A j = A j) (hb : ∀ j, A j * P j = A j)
    {n : ℕ} (hn : 0 < n) : (∑ j, z j • A j) ^ n = ∑ j, z j ^ n • A j ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      simp only [Nat.zero_add,pow_one]
    have e (j : J) : A j ^ n * P j = A j ^ n := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      rw [pow_succ,Matrix.mul_assoc,hb]
    rw [pow_succ,ih (Nat.pos_of_ne_zero h),block_product hP e ha]
    simp only [pow_succ]

end Holant.Pauli.Route

namespace Holant.Pauli.Slot

open Matrix Holant.Channel
open scoped Classical

variable {X A B : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] {U : Matrix X (A × B) ℂ}

theorem action_pow_pos (h : Uᴴ * U = 1) (M : Op A) {n : ℕ} (hn : 0 < n) :
    Slot.action U M ^ n = Slot.action U (M ^ n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n = 0
    · subst n
      simp only [Nat.zero_add,pow_one]
    rw [pow_succ,ih (Nat.pos_of_ne_zero e),Slot.action_mul h,← pow_succ]

end Holant.Pauli.Slot

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed Holant.Channel.Filtration.Local
open Holant.Pauli.Route Holant.ClassicalSum.Cycle.Transition Gauge Mixing Assembly
open Slot.Toral
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection} {A : W.Diagonal r}
  {he : ∀ p, N.e p = Equiv.refl D}

omit [DecidableEq D] in
theorem routeFrame_pow {x : W.Point} (A : W.Diagonal r) (M : Op (SpaceAt x)) (n : ℕ) :
    routeFrame A (M ^ n) = (routeFrame A M) ^ n := by
  induction n with
  | zero => simp only [pow_zero,routeFrame,Matrix.mul_one,rot_left]
  | succ n ih => rw [pow_succ,pow_succ,routeFrame_mul,ih]

omit [DecidableEq D] in
theorem routeFrame_adjoint {x : W.Point} (A : W.Diagonal r) (M : Op (SpaceAt x)) :
    routeFrame A Mᴴ = (routeFrame A M)ᴴ := by
  simp only [routeFrame,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem Travel.adjoint_power_fixes (H : Pauli.Physical S) (w t : ∀ v, Directions (r.localDirections v))
    (ha : W.Dual r A) {x : W.Point} {M : Op (SpaceAt x)} (g : W.Travel (r.updated w t) x x M)
    (hf : W.Flat (r.updated w t)) (n : ℕ) :
    ∀ i j, (routeFrame A (Mᴴ ^ (n*(Fintype.card D).factorial))) i j ≠ 0 → tag A x i = tag A x j := by
  have h := g.power_fixes_marks H w t ha hf
  have h' (i j) : (((routeFrame A M) ^ (Fintype.card D).factorial)ᴴ) i j ≠ 0 →
      tag A x i = tag A x j := fun e => (h j i (star_ne_zero.mp e)).symm
  have hp := Route.maps_marks_pow (tag A x) (1 : Equiv.Perm D) _
    (fun i j e => by rw [Equiv.Perm.one_apply]; exact h' i j e) n
  simp only [one_pow,Equiv.Perm.one_apply] at hp
  rw [routeFrame_pow,routeFrame_adjoint,Nat.mul_comm n,pow_mul,← Matrix.conjTranspose_pow]
  exact hp

theorem Schedule.central_reference (H : Pauli.Physical S) (u t : ∀ v, Directions (r.localDirections v))
    (ha : W.Dual r A) (hf : W.Flat (r.updated u t)) {x : W.Formal} (s : Schedule W he x x)
    {scale : ℕ} (hm : 0 < scale)
    (w : Periodic S (W.edgePlacement x) (W.edgeSectors x) (s.rows H hf).relation scale) :
    ∃ (M : ∀ j, Op (SpaceAt (pointAt x j))) (n : ℕ),
      0 < n ∧ n ≤ Fintype.card (D × D) ^ Fintype.card (W.item x.1).J ∧
      (∀ j, (W.Travel (r.updated u t) (pointAt x j) (pointAt x j) (M j) ∧ w.reference j = W.liftMap (M j)) ∨
        (w.reference j = Z (W.edgeSectors x j) (W.edgeSectors x j) ∧ M j = 1)) ∧
      ∃ R : Rot (N.Kept x.1), R.val ∈ N.returnSet x.1 ∧
        (∀ p ∈ toral (N.returnSet x.1) (r.Q x.1), Commute R.val (realRotate (r.Q x.1) p)) ∧
        ∃ z : (W.item x.1).J → ℂ, (∀ j, z j ≠ 0) ∧
          expand (N.inclusion x.1) R.val = ∑ j, z j •
            Slot.action ((W.item x.1).L.position x.2 j) ((M j)ᴴ ^ (w.power*n*(Fintype.card D).factorial)) := by
  obtain ⟨M,n,hn,hb,hM,R,hR,z,hz,heq⟩ := s.unitary_reference H hf hm w
  let k := (Fintype.card D).factorial
  have hk : 0 < k := Nat.factorial_pos _
  let U := N.inclusion x.1
  let P := W.item x.1
  let V := P.L.position x.2
  let B := fun j => (M j)ᴴ ^ (w.power*n)
  let T := fun j => Slot.action (V j) (B j)
  let R' : Rot (N.Kept x.1) := R^k
  have hi : Uᴴ * U = 1 := (N.oriented x.1).iso
  have hv (j : P.J) : (V j)ᴴ * V j = 1 := P.L.position_iso x.2 j
  have hE (j : P.J) : Slot.action (V j) 1 = P.E j := (Slot.action_one _).trans (P.L.position_range x.2 j)
  have hl (j : P.J) : P.E j * T j = T j := by
    rw [← hE j,show T j = Slot.action (V j) (B j) from rfl,Slot.action_mul (hv j),Matrix.one_mul]
  have hr (j : P.J) : T j * P.E j = T j := by
    rw [← hE j,show T j = Slot.action (V j) (B j) from rfl,Slot.action_mul (hv j),Matrix.mul_one]
  have hPow (e : ℕ) : R.val ^ e ∈ N.returnSet x.1 := by
    induction e with
    | zero =>
      rw [pow_zero]
      change (N.position x.1).Allows S (Channel.expand U 1)
      rw [Channel.expand,Matrix.mul_one]
      exact (N.oriented x.1).gate
    | succ e ih => rw [pow_succ]; exact returns.mul hi ih hR
  have hRp : (R').val = R.val^k := by simp [R']
  have hFinal : Channel.expand U R'.val = ∑ j, z j ^ k • Slot.action (V j) ((M j)ᴴ ^ (w.power*n*k)) := by
    have hEq : expand U (R.val^k) = (expand U R.val)^k := by
      obtain ⟨v,ev⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [ev]
      exact (expand_pow hi _ _).symm
    rw [hRp,hEq,show expand U R.val = ∑ j, z j • T j from heq,block_power P.panel.sectors hl hr hk]
    simp only [T,Slot.action_pow_pos (hv _) _ hk,B,← pow_mul]; rfl
  refine ⟨M,n,hn,hb,hM,R',hRp.symm ▸ hPow k,?_,fun j => z j^k,fun j => pow_ne_zero _ (hz j),hFinal⟩
  intro p hp
  have hcomm (j : P.J) : Commute (Slot.action (V j) ((M j)ᴴ ^ (w.power*n*k)))
      (expand U (realRotate (r.Q x.1) p)) := by
    have g : W.Travel (r.updated u t) (pointAt x j) (pointAt x j) (M j) := by
      rcases hM j with ⟨h,_⟩|⟨_,h⟩
      · exact h
      rw [h]
      exact .refl _
    have ht : expand U (realRotate (r.Q x.1) p) =
        expand (N.rotated r.Q x.1) (Matrix.diagonal (Complex.ofReal ∘ p)) := by
      change expand U (expand (r.Q x.1).val (Matrix.diagonal (Complex.ofReal ∘ p))) =
        expand (U * (r.Q x.1).val) (Matrix.diagonal (Complex.ofReal ∘ p))
      rw [expand_comp]
    rw [ht]
    exact (A x.1).slot_commutes H j x.2 _ hp (g.adjoint_power_fixes H u t ha hf (w.power*n))
  show R'.val * realRotate (r.Q x.1) p = realRotate (r.Q x.1) p * R'.val
  apply (show Function.Injective (expand U) from fun B E h => by
    have v := congrArg (expand Uᴴ) h
    simpa only [expand_pull hi] using v)
  rw [← expand_mul hi,← expand_mul hi,hFinal,Matrix.sum_mul,Matrix.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Matrix.smul_mul,Matrix.mul_smul,(hcomm j).eq]

end Holant.Pauli.Sites.Selection
