import Holant.ClassicalToralLabels
import Holant.MachineFuseView

/-! An action on one position commutes with the original physical toral
directions whenever its blocks preserve that position's weight marks. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli.Sites.Profile.Diagonal

open Matrix Holant.Channel Holant.Cook.Directed Change Slot.Toral Gauge Mixing
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {p : Σ v, I v} {P : N.Profile p}
  (A : P.Diagonal r)

theorem slot_commutes (H : Pauli.Physical S) (j : P.J) (i : P.L.I)
    (M : Op (P.L.T j i)) {z : N.Kept p → ℝ} (hz : z ∈ toral (N.returnSet p) (r.Q p))
    (h : ∀ x y, ((A.F j i).valᴴ * M * (A.F j i).val) x y ≠ 0 → A.mark j i x = A.mark j i y) :
    Commute (Slot.action (P.L.position i j) M)
      (Channel.expand (N.rotated r.Q p) (Matrix.diagonal (Complex.ofReal ∘ z))) := by
  let V := P.L.V j
  let F := A.F j
  let U := Slot.Toral.columns V F
  let A' := Channel.expand (N.rotated r.Q p) (Matrix.diagonal (Complex.ofReal ∘ z))
  let D := Matrix.diagonal (Complex.ofReal ∘ z ∘ A.label j)
  let T : ∀ k, Op (P.L.T j k) := Function.update (fun _ => 1) i M
  let B := fun k => (F k).valᴴ * T k * (F k).val
  let L := Change.kron (Change.select B {i})
  have hM : T i = M := Function.update_self _ _ _
  have hLift : Slot.action (P.L.position i j) M = Channel.expand U L := by
    rw [← hM]
    change Slot.action (Slot.chart V i) (T i) = Channel.expand U L
    rw [Slot.Hilbert.one_action]
    change Channel.expand V (kron (select T {i})) = Channel.expand (V * kron (fun k => (F k).val)) L
    rw [← expand_comp]
    have e : Channel.expand (kron (fun k => (F k).val)) L = kron (select T {i}) := by
      change Channel.expand (kron (fun k => (F k).val)) (kron (select B {i})) = _
      simp only [Channel.expand,kron_star,kron_mul]
      apply congrArg kron
      funext k
      by_cases e : k = i
      · subst k
        simp only [select,Finset.mem_singleton_self,ite_true,B,Matrix.mul_assoc]
        rw [rot_right,Matrix.mul_one,← Matrix.mul_assoc (F i).val (F i).valᴴ,rot_right,Matrix.one_mul]
      simp only [select,Finset.mem_singleton,ite_eq_right e,Matrix.mul_one,rot_right]
    exact (congrArg (Channel.expand V) e).symm
  have hL : Commute L D := by
    ext a b
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases hn : L a b = 0
    · rw [hn,zero_mul,mul_zero]
    have hp : (Change.Bundle.view (P.L.T j) ({i}ᶜ)).read a =
        (Change.Bundle.view (P.L.T j) ({i}ᶜ)).read b := by
      by_contra e
      change kron (select B {i}) a b ≠ 0 at hn
      rw [Change.select_one,ite_eq_right e] at hn
      exact hn rfl
    have he : B i (a i) (b i) ≠ 0 := by
      change kron (select B {i}) a b ≠ 0 at hn
      rwa [Change.select_one,ite_eq_left hp] at hn
    have hm (k : P.L.I) : A.mark j k (a k) = A.mark j k (b k) := by
      by_cases e : k = i
      · subst k
        exact h _ _ (by simpa only [B,F,hM] using he)
      have hw := (Change.Bundle.view (P.L.T j) ({i}ᶜ)).eq a b |>.mp hp k (by simp [e])
      exact congrArg (A.mark j k) hw
    have e := A.total j H hm hz
    change L a b * (z (A.label j b) : ℂ) = (z (A.label j a) : ℂ) * L a b
    rw [e,mul_comm]
  have ha : A' * U = U * D := (A.fit j).action (r.occupied P j) hz Complex.ofReal
  have hdiag {Y : Type} [DecidableEq Y] (q : Y → ℝ) :
      (Matrix.diagonal (Complex.ofReal ∘ q))ᴴ = Matrix.diagonal (Complex.ofReal ∘ q) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext x
    simp
  have hA : A'ᴴ = A' := by
    change (Channel.expand _ (Matrix.diagonal (Complex.ofReal ∘ z)))ᴴ = Channel.expand _ _
    rw [expand_star,hdiag]
  have hD : Dᴴ = D := hdiag (z ∘ A.label j)
  have ha' : Uᴴ * A' = D * Uᴴ := by
    have e := congrArg Matrix.conjTranspose ha
    simpa only [Matrix.conjTranspose_mul,hA,hD] using e
  change Slot.action (P.L.position i j) M * A' = A' * Slot.action (P.L.position i j) M
  rw [hLift]
  calc
    _ = U * (L * D) * Uᴴ := by simp only [Channel.expand,Matrix.mul_assoc,ha']
    _ = U * (D * L) * Uᴴ := by rw [hL.eq]
    _ = _ := by
      simp only [Channel.expand,Matrix.mul_assoc]
      rw [← Matrix.mul_assoc A' U,ha,Matrix.mul_assoc]

end Holant.Pauli.Sites.Profile.Diagonal
