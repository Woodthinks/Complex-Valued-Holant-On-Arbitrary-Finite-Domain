import Holant.MachineRegisterPrimal

/-!
# Projector packets in the machine gauges

Lines may be conjugated independently at each physical wire. The
new matrices are still complete orthogonal idempotents in the
algebraic sense. All fitting equations transform by conjugation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Oracle.Chart.Weyl
open Matrix Relay

variable {D I K Ω E : Type} [Fintype D] [Field Ω] [Field K]
  {Q : I → Label D Ω} {U V : Matrix D D Ω} {d : ℕ}

def shear (U V : Matrix D D Ω) (P : I → Label D Ω) (i : I) :=
  Stack.action U V * P i * Stack.action V U

variable [DecidableEq D] [Fintype I]

omit [Fintype I] in
theorem shear_cut (h : Cut Q) (vu : V * U = 1) :
    Cut (shear U V Q) := by
  let A := Stack.action U V
  let B := Stack.action V U
  have ba : B * A = 1 := Stack.inv vu
  have e (i j) : shear U V Q i * shear U V Q j = A * (Q i * Q j) * B := by
    change A * Q i * B * (A * Q j * B) = _
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B A,ba,Matrix.one_mul]
  refine ⟨fun i => by rw [e,h.idem]; rfl,fun i j ne => by
    rw [e,h.orth _ _ ne,Matrix.mul_zero,Matrix.zero_mul],?_⟩
  intro i hi
  apply h.live i
  change A * Q i * B = 0 at hi
  have z := congrArg (fun M => B * M * A) hi
  simp only [← Matrix.mul_assoc,ba,Matrix.one_mul,Matrix.mul_zero,Matrix.zero_mul] at z
  rwa [Matrix.mul_assoc,ba,Matrix.mul_one] at z

omit [Fintype I] in
theorem Applicable.shear (h : Applicable d Q) (uv : U * V = 1) (vu : V * U = 1) :
    Applicable d (Weyl.shear U V Q) := by
  obtain ⟨A,L,_,_,_,_,_,ha,hl,u,v,t,hf⟩ := h
  exact ⟨A,L,_,_,_,_,_,ha,hl,_,_,_,hf.move uv vu⟩

variable [Fintype E] [DecidableEq E] (θ : K →+* Ω)
  (e : E ≃ D) {R : I → Label E K}

omit [Fintype I] in
theorem recovered (h : Cut Q) (a : Applicable d Q) (uv : U * V = 1) (vu : V * U = 1)
    (r : ∀ i, (R i).map θ = reframe e (shear U V Q) i) :
    Cut R ∧ Applicable d (fun i => (R i).map θ) := by
  have w : (fun i => (R i).map θ) = reframe e (shear U V Q) := funext r
  constructor
  · apply Cut.reflected θ
    change Cut (fun i => (R i).map θ)
    rw [w]
    exact cut_reframe e (shear_cut h vu)
  rw [w]
  exact (a.shear uv vu).reframe e

variable {J : Type} [Fintype J] [DecidableEq J] {A G : J → Type}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {P : ∀ i, G i → Label (A i) Ω} {x : (∀ i, A i) → Ω}
    {Y Z : ∀ i, Matrix (A i) (A i) Ω}

theorem Tested.shear (t : Tested P x) (yz : ∀ i, Y i * Z i = 1) (zy : ∀ i, Z i * Y i = 1)
    {T : Type} [Fintype T] [DecidableEq T] {B L : T → Type} [∀ i, Fintype (B i)]
    (p : T ≃ J) (u : ∀ i, A (p i) ≃ B i)
    {R : ∀ i, L i → Label (B i) Ω}
    (labels : ∀ i j, ∃ k, R i j =
      reframe (u i).symm (Weyl.shear (Y (p i)) (Z (p i)) (P (p i))) k)
    {a : Ω} (ha : a ≠ 0) :
    Tested R (a • ((kron Y *ᵥ x) ∘ (positions p u).symm)) := by
  obtain ⟨g,hg,hn⟩ := t.gauge yz zy
  apply Tested.scale _ ha
  refine ⟨_,ProductTest.pad p u hg ?_,(reindexed_dot _ _ _).trans hn⟩
  intro i j
  obtain ⟨k,hk⟩ := labels i j
  refine .inr ⟨k,?_⟩
  rw [hk]
  ext ⟨a,c⟩ ⟨b,f⟩
  simp only [reframe,Matrix.submatrix_apply,Equiv.prodCongr_apply,Prod.map_apply,
    Equiv.symm_apply_apply]
  rfl

end Holant.Oracle.Chart.Weyl
