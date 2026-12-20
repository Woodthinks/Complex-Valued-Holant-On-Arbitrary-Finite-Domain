import Holant.MachineRegisteredNormalized

/-! Nonzero proportionality is tested by vanishing two by two
minors. The test descends through field embeddings and is unchanged
by an injective change of basis or independent nonzero scalings. -/

set_option autoImplicit false
set_option maxHeartbeats 290000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix Quadratic Descent
open scoped Classical


variable {K L A B : Type} [Field K] [Field L]

def ProbeRay (x y : A → K) : Prop :=
  x ≠ 0 ∧ ∃ c : K,c ≠ 0 ∧ y = c • x

namespace ProbeRay

variable {x y : A → K}

theorem right_ne (h : ProbeRay x y) : y ≠ 0 := by
  obtain ⟨nx,c,nc,rfl⟩ := h
  exact smul_ne_zero nc nx

theorem check : ProbeRay x y ↔
    x ≠ 0 ∧ y ≠ 0 ∧ ∀ i j,x i * y j = y i * x j := by
  constructor
  · intro h
    refine ⟨h.1,h.right_ne,?_⟩
    obtain ⟨_,c,_,rfl⟩ := h
    intro i j
    simp only [Pi.smul_apply,smul_eq_mul]
    ac_rfl
  · rintro ⟨nx,ny,eq⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nx
    change x i ≠ 0 at hi
    have move : y = (y i / x i) • x := by
      funext j
      change y j = y i / x i * x j
      apply mul_left_cancel₀ hi
      rw [eq,← mul_assoc,mul_div_cancel₀ _ hi]
    refine ⟨nx,y i / x i,?_,move⟩
    intro gone
    rw [gone,zero_smul] at move
    exact ny move

theorem map_iff (φ : K →+* L) :
    ProbeRay (φ ∘ x) (φ ∘ y) ↔ ProbeRay x y := by
  have zero (u : A → K) : φ ∘ u = 0 ↔ u = 0 := by
    constructor
    · intro h
      funext i
      exact φ.injective ((congrFun h i).trans (map_zero φ).symm)
    · intro h
      rw [h]
      funext i
      exact map_zero φ
  rw [check,check]
  simp only [ne_eq,zero,Function.comp_apply,← map_mul,φ.injective.eq_iff]

theorem scaled {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ProbeRay (a • x) (b • y) ↔ ProbeRay x y := by
  rw [check,check]
  have nx : a • x ≠ 0 ↔ x ≠ 0 := ⟨fun h z => h (by rw [z,smul_zero]),smul_ne_zero ha⟩
  have ny : b • y ≠ 0 ↔ y ≠ 0 := ⟨fun h z => h (by rw [z,smul_zero]),smul_ne_zero hb⟩
  rw [nx,ny]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  refine forall_congr' fun i => forall_congr' fun j => ?_
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [show a * x i * (b * y j) = (a*b) * (x i * y j) from by ac_rfl,
    show b * y i * (a * x j) = (a*b) * (y i * x j) from by ac_rfl]
  exact ⟨mul_left_cancel₀ (mul_ne_zero ha hb),congrArg ((a*b) * ·)⟩

theorem mulVec_iff [Fintype A] [Fintype B] [DecidableEq A]
    (U : Matrix B A K) (V : Matrix A B K) (undo : V * U = 1) :
    ProbeRay (U *ᵥ x) (U *ᵥ y) ↔ ProbeRay x y := by
  have back (z : A → K) : V *ᵥ (U *ᵥ z) = z := by
    rw [Matrix.mulVec_mulVec,undo,Matrix.one_mulVec]
  constructor
  · rintro ⟨nx,c,live,eq⟩
    refine ⟨fun z => nx (by rw [z,Matrix.mulVec_zero]),c,live,?_⟩
    have move := congrArg (fun u => V *ᵥ u) eq
    rwa [back,Matrix.mulVec_smul,back] at move
  · rintro ⟨nx,c,live,rfl⟩
    refine ⟨?_,c,live,Matrix.mulVec_smul ..⟩
    intro zero
    exact nx ((back x).symm.trans (by rw [zero,Matrix.mulVec_zero]))

end ProbeRay

end Holant.Oracle.Chart.Weyl
