import Holant.ClassicalRouteCut

/-! A pure step uses the same coefficient matrix before and after
embedding on the physical matrix wires. The outgoing dual basis is
conjugate, so the embeddings cancel at every intermediate point. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace Holant.Pauli.Sites

open Matrix Holant.Channel Holant.Cook.Directed Conditional Slot Change
open Holant.ClassicalSum.Cycle.Transition
open scoped Classical MatrixOrder ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}

namespace Profile

open Slot.Hilbert Slot.Toral

variable {t : N.Sources} {A : N.Profile t.val} {B : N.Profile (N.σ t.val)}

theorem wire_lift (h : B = A.reverse (t := t)) (he : N.e t.val = Equiv.refl D)
    (a : A.Point) :
    let x := lift (A.L.position a.2 a.1)
    let b := Profile.flip t h a
    let y := lift (B.L.position b.2 b.1)
    let M := Profile.wire t h a
    adjointAction M * yᴴ = xᵀ ∧ adjointAction Mᵀ * xᴴ = yᵀ := by
  subst B
  let x := lift (A.L.position a.2 a.1)
  let y := lift (Sites.reverse (N.e t.val) (A.L.position a.2 a.1))
  have eq : y = xᴴᵀ := by
    change lift (Sites.reverse (N.e t.val) (A.L.position a.2 a.1)) = _
    rw [lift_reverse,he]
    rfl
  change adjointAction (1 : Op (A.Fiber a)) * yᴴ = xᵀ ∧
    adjointAction (1 : Op (A.Fiber a))ᵀ * xᴴ = yᵀ
  rw [eq,Matrix.transpose_one,Slot.Toral.action_one,Matrix.one_mul,Matrix.one_mul,
    Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
    Matrix.conjTranspose_conjTranspose,Matrix.transpose_transpose]
  exact ⟨rfl,rfl⟩

end Profile

namespace Selection

open Slot.Hilbert Slot.Toral

abbrev pointLift (x : W.Point) := lift ((W.item x.1).L.position x.2.2 x.2.1)

theorem pointLift_iso (x : W.Point) : (W.pointLift x)ᴴ * W.pointLift x = 1 :=
  iso ((W.item x.1).L.position_iso x.2.2 x.2.1)

theorem Wire.lift_right {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}
    (h : W.Wire x y M) (he : ∀ p, N.e p = Equiv.refl D) :
    adjointAction M * (W.pointLift y)ᴴ = (W.pointLift x)ᵀ := by
  cases h with
  | forward t a => exact (Profile.wire_lift (W.dual t) (he t.val) a).1
  | backward t a => exact (Profile.wire_lift (W.dual t) (he t.val) a).2

def embedded {x y : W.Point} (M : Matrix (SpaceAt x) (SpaceAt y) ℂ) :=
  W.pointLift x * adjointAction M * (W.pointLift y)ᴴ

theorem embedded_comp {x y z : W.Point}
    {M : Matrix (SpaceAt x) (SpaceAt y) ℂ} {T : Matrix (SpaceAt y) (SpaceAt z) ℂ}
    (hM : Proportional M) (hT : Proportional T) :
    W.embedded M * W.embedded T = W.embedded (M * T) := by
  unfold embedded
  rw [hM.action_mul hT]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (W.pointLift y)ᴴ (W.pointLift y), W.pointLift_iso,
    Matrix.one_mul]

theorem embedded_loop {x : W.Point} (M : Op (SpaceAt x)) :
    W.embedded M = expand (W.pointLift x) (adjointAction M) := rfl

theorem embedded_pure {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}
    (h : Proportional M) :
    Pure (W.pointSpace x) (W.pointSpace y) (W.embedded M) (W.embedded M)ᴴ := by
  let X := W.pointLift x
  let Y := W.pointLift y
  let A := adjointAction M
  have hx : Xᴴ * X = 1 := W.pointLift_iso x
  have hy : Yᴴ * Y = 1 := W.pointLift_iso y
  have hu : A * Aᴴ = 1 ∧ Aᴴ * A = 1 := h.action_unitary
  change Pure (X * Xᴴ) (Y * Yᴴ) (X * A * Yᴴ) (X * A * Yᴴ)ᴴ
  refine ⟨?_,?_,?_,?_⟩
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Yᴴ Y,hy,Matrix.one_mul,
      ← Matrix.mul_assoc A Aᴴ,hu.1,Matrix.one_mul]
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Xᴴ X,hx,Matrix.one_mul,
      ← Matrix.mul_assoc Aᴴ A,hu.2,Matrix.one_mul]
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Xᴴ X,hx,Matrix.one_mul]
  · simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Yᴴ Y,hy,Matrix.one_mul]

theorem embedded_step {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}
    (h : Proportional M) :
    Step (W.pointSpace x) (W.pointSpace y) (W.embedded M)
      (Holant.ClassicalSum.Cycle.Transition.C (W.embedded M) (W.embedded M)ᴴ) True :=
  ⟨legal ((W.item x.1).L.position_iso x.2.2 x.2.1),
    legal ((W.item y.1).L.position_iso y.2.2 y.2.1),
    fun _ => ⟨_,W.embedded_pure h,rfl⟩,fun n => (n trivial).elim⟩

variable [DecidableEq D] {f : ∀ u, Config (Local I (fun _ => D) u) → ℂ}

theorem transition_wire_pure (hf : W.Flat f) (he : ∀ p, N.e p = Equiv.refl D)
    (u : V) (a : W.LabelsAt u) {c : ℂ} {i j : W.Positions u}
    (hr : Change.Ready (c • W.ketAt f u a)) (b : hr.Bond i j)
    (Q : Change.Paired (c • W.ketAt f u a) i j)
    {y : W.Point} {L : Matrix (SpaceAt (W.point u a j)) (SpaceAt y) ℂ}
    (h : W.Wire (W.point u a j) y L) :
    let M : Matrix (SpaceAt (W.point u a i)) (SpaceAt (W.point u a j)) ℂ := Q.W
    let T := W.embedded (x := W.point u a i) (y := y) (M * L)
    W.transition f u i j a = Holant.ClassicalSum.Cycle.Transition.C T Tᴴ := by
  let M : Matrix (SpaceAt (W.point u a i)) (SpaceAt (W.point u a j)) ℂ := Q.W
  change _ = Holant.ClassicalSum.Cycle.Transition.C
    (W.embedded (x := W.point u a i) (y := y) (M * L))
    (W.embedded (x := W.point u a i) (y := y) (M * L))ᴴ
  rw [W.transition_pure i j a hf hr b Q]
  have e : W.embedded (x := W.point u a i) (y := y) (M * L) =
      W.connector u i j a Q.W := by
    unfold embedded
    have hv : Slot.Toral.Proportional L := hf.passage h.passage
    have hm : Slot.Toral.Proportional M := hf.proportional a hr b Q
    rw [hm.action_mul hv,Matrix.mul_assoc (W.pointLift (W.point u a i)),
      Matrix.mul_assoc (adjointAction M), h.lift_right he, ← Matrix.mul_assoc]
    rfl
  rw [e]

omit [DecidableEq D] in
theorem Leap.proportional (hf : W.Flat f) {x y : W.Point}
    {M : Matrix (SpaceAt x) (SpaceAt y) ℂ} (g : W.Leap f x y M) :
    Proportional M := by
  cases g with
  | pair u a c hr i j h Q e =>
    exact (hf.proportional a hr h Q).mul (hf.passage e.passage)

omit [DecidableEq D] in
theorem Travel.proportional (hf : W.Flat f) {x y : W.Point}
    {M : Matrix (SpaceAt x) (SpaceAt y) ℂ} (g : W.Travel f x y M) :
    Proportional M := by
  induction g with
  | refl => exact Proportional.id
  | cons h _ ih => exact (h.proportional hf).mul ih

end Selection
end Holant.Pauli.Sites
