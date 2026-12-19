import Holant.ChannelFlagFactorLifts
import Holant.MachineTerminalJointGauge

/-! An integral reciprocal product change has integral reciprocal
slot changes. Normalize the individual factors at live entries, and
use the full inverse to show each local coupling is a unit. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame

open Matrix Weyl Channel.Filtration.Rigid
open scoped Classical

variable {I O K : Type} [Fintype I] [DecidableEq I] [CommRing O] [Field K]
  {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
  {φ : O →+* ℂ} {ρ : O →+* K}

omit [∀ i, Nonempty (A i)] in
private theorem recover_factors (hφ : Function.Injective φ) (unit : ∀ z, ρ z ≠ 0 → IsUnit z)
    {H : Matrix (Word A) (Word A) O} {c : ℂ} {X : ∀ i, Matrix (A i) (A i) ℂ}
    (shape : H.map φ = c • kron X) (live : H.map ρ ≠ 0) :
    ∃ (s : O) (F : ∀ i, Matrix (A i) (A i) O), ρ s ≠ 0 ∧
      H.map ρ = ρ s • kron (fun i => (F i).map ρ) ∧
      ∀ i, ∃ z : ℂ, (F i).map φ = z • X i := by
  let h : Pieces.Data O Unit A A := fun _ x y => H y x
  have split : Pieces.Factor φ h (fun _ => c) X := fun _ x y =>
    congrArg (fun Z : Matrix (Word A) (Word A) ℂ => Z y x) shape
  have entry : ∃ x y, ρ (H y x) ≠ 0 := by
    by_contra! zero
    exact live (Matrix.ext fun x y => zero y x)
  obtain ⟨x,y,xy⟩ := entry
  obtain ⟨a,F,hF,_,eq⟩ := split.integral hφ unit (r := ()) (x := x) (y := y) xy
  have spec : H.map ρ = ρ (a ()) • kron (fun i => (F i).map ρ) := by
    ext y x
    change ρ (h () x y) = _
    rw [hF]
    simp only [Pieces.product,kron,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,Matrix.map_apply,map_mul,map_prod]
  exact ⟨a (),F,fun z => live (by rw [spec,z,zero_smul]),spec,eq⟩

private theorem scalar_product (hφ : Function.Injective φ)
    {D : Type} [Fintype D] [Nonempty D] {F G : Matrix D D O} {X Y : Matrix D D ℂ}
    {c d : ℂ} (f : F.map φ = c • X) (g : G.map φ = d • Y) (xy : X * Y = 1) (yx : Y * X = 1)
    (a : D) : ∃ z : O, F * G = z • 1 ∧ G * F = z • 1 := by
  let z := (F * G) a a
  have fg : (F * G).map φ = (c*d) • 1 := by
    rw [Matrix.map_mul,f,g,Matrix.smul_mul,Matrix.mul_smul,xy,smul_smul]
  have gf : (G * F).map φ = (c*d) • 1 := by
    rw [Matrix.map_mul,g,f,Matrix.smul_mul,Matrix.mul_smul,yx,smul_smul,mul_comm d c]
  have val : φ z = c*d := by
    simpa only [z,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one] using
      congrArg (fun M : Matrix D D ℂ => M a a) fg
  have mapZ : ((z • 1 : Matrix D D O).map φ) = (c*d) • 1 := by
    ext i j
    by_cases e : i = j <;> simp [e,val]
  refine ⟨z,Matrix.ext fun i j => hφ ?_,Matrix.ext fun i j => hφ ?_⟩
  · exact congrArg (fun M : Matrix D D ℂ => M i j) (fg.trans mapZ.symm)
  · exact congrArg (fun M : Matrix D D ℂ => M i j) (gf.trans mapZ.symm)

theorem lift_product_change (hφ : Function.Injective φ) (unit : ∀ z, ρ z ≠ 0 → IsUnit z)
    {H J : Matrix (Word A) (Word A) O} {s t : ℂ}
    {X Z : ∀ i, Matrix (A i) (A i) ℂ}
    (source : H.map φ = s • kron X) (inverse : J.map φ = t • kron Z)
    (xz : ∀ i, X i * Z i = 1) (zx : ∀ i, Z i * X i = 1)
    (reciprocal : H.map ρ * J.map ρ = 1) :
    ∃ (c : K) (F G : ∀ i, Matrix (A i) (A i) O), c ≠ 0 ∧
      (∀ i, F i * G i = 1 ∧ G i * F i = 1) ∧
      H.map ρ = c • kron (fun i => (F i).map ρ) ∧
      J.map ρ = c⁻¹ • kron (fun i => (G i).map ρ) ∧
      ∀ i, ∃ a b : ℂ, (F i).map φ = a • X i ∧ (G i).map φ = b • Z i := by
  have live₁ : H.map ρ ≠ 0 := by
    intro h
    rw [h,Matrix.zero_mul] at reciprocal
    exact zero_ne_one reciprocal
  have live₂ : J.map ρ ≠ 0 := by
    intro h
    rw [h,Matrix.mul_zero] at reciprocal
    exact zero_ne_one reciprocal
  obtain ⟨c,F,hc,hF,eqF⟩ := recover_factors hφ unit source live₁
  obtain ⟨d,G,_,hG,eqG⟩ := recover_factors hφ unit inverse live₂
  choose a ha using eqF
  choose b hb using eqG
  choose q hq using fun i => scalar_product hφ (ha i) (hb i) (xz i) (zx i) (Classical.choice inferInstance)
  have hunit (i : I) : ρ (q i) ≠ 0 := by
    intro hzero
    have hz : (F i).map ρ * (G i).map ρ = 0 := by
      rw [← Matrix.map_mul,(hq i).1]
      ext x y
      simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul,hzero,zero_mul,Matrix.zero_apply]
    have kron_zero : kron (fun j => (F j).map ρ * (G j).map ρ) = 0 := by
      ext x y
      exact Finset.prod_eq_zero (Finset.mem_univ i) (congrFun (congrFun hz (x i)) (y i))
    have h := reciprocal
    rw [hF,hG,Matrix.smul_mul,Matrix.mul_smul,smul_smul,kron_mul,kron_zero,smul_zero] at h
    exact zero_ne_one h
  let u (i : I) := (unit (q i) (hunit i)).unit.inv
  have inv (i : I) : u i * q i = 1 := (unit (q i) (hunit i)).unit.inv_val
  let G' (i : I) := u i • G i
  have pair (i : I) : F i * G' i = 1 ∧ G' i * F i = 1 := by
    constructor
    · unfold G'
      rw [Matrix.mul_smul,(hq i).1,smul_smul,inv,one_smul]
    · unfold G'
      rw [Matrix.smul_mul,(hq i).2,smul_smul,inv,one_smul]
  let T := (ρ c)⁻¹ • kron (fun i => (G' i).map ρ)
  have left : T * H.map ρ = 1 := by
    unfold T
    rw [hF,Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ hc,one_smul,kron_mul]
    have each (i : I) : (G' i).map ρ * (F i).map ρ = 1 := by
      rw [← Matrix.map_mul,(pair i).2,Matrix.map_one _ (map_zero ρ) (map_one ρ)]
    simp only [each,kron_one]
  have invEq : J.map ρ = T := by
    calc
      _ = (T * H.map ρ) * J.map ρ := by rw [left,Matrix.one_mul]
      _ = T := by rw [Matrix.mul_assoc,reciprocal,Matrix.mul_one]
  refine ⟨ρ c,F,G',hc,pair,hF,invEq,fun i => ⟨a i,φ (u i) * b i,ha i,?_⟩⟩
  ext x y
  have spec := congrArg (fun W : Matrix (A i) (A i) ℂ => W x y) (hb i)
  simp only [G',Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul] at spec ⊢
  rw [spec,mul_assoc]

variable {D : Type} [Fintype D]

theorem lift_between_fitted_frames (hφ : Function.Injective φ) (unit : ∀ z, ρ z ≠ 0 → IsUnit z)
    {U U' : Matrix D (Word A) O} {V V' : Matrix (Word A) D O}
    {P : Matrix D D ℂ} {Q : I → Matrix (D × D) (D × D) ℂ}
    {C : I → Matrix (Word A × Word A) (Word A × Word A) ℂ}
    {P' : Matrix D D K} {Q' : I → Matrix (D × D) (D × D) K}
    {C' : I → Matrix (Word A × Word A) (Word A × Word A) K}
    (before : Fits P Q C (U.map φ) (V.map φ)) (after : Fits P Q C (U'.map φ) (V'.map φ))
    (locus : SlotLocus C)
    (before' : Fits P' Q' C' (U.map ρ) (V.map ρ)) (after' : Fits P' Q' C' (U'.map ρ) (V'.map ρ)) :
    ∃ (s : ℂ) (X Z : ∀ i, Matrix (A i) (A i) ℂ) (c : K) (F G : ∀ i, Matrix (A i) (A i) O),
      s ≠ 0 ∧ c ≠ 0 ∧ (V' * U).map φ = s • kron X ∧ (V * U').map φ = s⁻¹ • kron Z ∧
      (V' * U).map ρ = c • kron (fun i => (F i).map ρ) ∧
      (V * U').map ρ = c⁻¹ • kron (fun i => (G i).map ρ) ∧
      ∀ i, (F i * G i = 1 ∧ G i * F i = 1) ∧
        ∃ a b : ℂ, (F i).map φ = a • X i ∧ (G i).map φ = b • Z i := by
  obtain ⟨s,X,Z,hs,xz,zx,source,inverse⟩ := before.product_change after locus
  have h : (V' * U).map φ = s • kron X := by rw [Matrix.map_mul]; exact source
  have g : (V * U').map φ = s⁻¹ • kron Z := by rw [Matrix.map_mul]; exact inverse
  have inv : (V' * U).map ρ * (V * U').map ρ = 1 := by
    rw [Matrix.map_mul,Matrix.map_mul]
    exact (before'.change_inverse after').1
  obtain ⟨c,F,G,hc,pair,f,g',maps⟩ := lift_product_change hφ unit h g xz zx inv
  exact ⟨s,X,Z,c,F,G,hs,hc,h,g,f,g',fun i => ⟨pair i,maps i⟩⟩

end Holant.Oracle.Chart.JointFrame
