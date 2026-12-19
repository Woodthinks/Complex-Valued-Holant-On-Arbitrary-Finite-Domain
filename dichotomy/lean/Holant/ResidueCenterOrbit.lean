import Holant.ResidueCentralAtoms
import Holant.ResidueProjectionBaseChange
import Holant.MachineChartDegree

/-! Frobenius permutes the primitive central idempotents of the
transport algebra. The certificate keeps the ambient matrices fixed,
so the permutation bound applies to their actual entries. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix
open scoped Classical Kronecker

variable {I K A : Type} [Field K] [Ring A] [Algebra K A]
  {B : I → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] [∀ i, Nonempty (B i)]

def idempotentLabels (e : A ≃ₐ[K] ∀ i, Matrix (B i) (B i) K) : I ≃ {a : A // CentralAtom a} :=
  Equiv.ofBijective (fun i => ⟨e.symm (Pi.single i 1),
    centralAtom_map e.symm.toRingEquiv (centralAtom_single i)⟩) (by
      constructor
      · intro i j he
        by_contra hn
        have hu := congrArg (fun z : {a : A // CentralAtom a} => e z.val i) he
        change e (e.symm (Pi.single i 1)) i = e (e.symm (Pi.single j 1)) i at hu
        simp only [e.apply_symm_apply,Pi.single_eq_same,Pi.single_eq_of_ne hn] at hu
        exact one_ne_zero hu
      · intro a
        obtain ⟨i,hi⟩ := centralAtom_exists_single (centralAtom_map e.toRingEquiv a.property)
        exact ⟨i,Subtype.ext (e.injective ((e.apply_symm_apply _).trans hi.symm))⟩)

private def atomEquiv (σ : A ≃+* A) : Equiv.Perm {a : A // CentralAtom a} where
  toFun a := ⟨σ a.val,centralAtom_map σ a.property⟩
  invFun a := ⟨σ.symm a.val,centralAtom_map σ.symm a.property⟩
  left_inv a := Subtype.ext (σ.symm_apply_apply a.val)
  right_inv a := Subtype.ext (σ.apply_symm_apply a.val)

theorem permutes_idempotents (e : A ≃ₐ[K] ∀ i, Matrix (B i) (B i) K) (σ : A ≃+* A) :
    ∃ p : Equiv.Perm I, ∀ i, e.symm (Pi.single (p i) 1) = σ (e.symm (Pi.single i 1)) := by
  let l := idempotentLabels e
  let p := (l.trans (atomEquiv σ)).trans l.symm
  refine ⟨p,fun i => ?_⟩
  exact congrArg Subtype.val (l.apply_symm_apply (atomEquiv σ (l i)))

variable {X Y Z Ω : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Field Ω]

private theorem supported_map_one {J : Type} [Field J] (F : Matrix (X × Y) Z J)
    (σ : J →+* Ω) {D : Matrix X X J} (hD : Supported F 1 D) :
    Supported (F.map σ) 1 (D.map σ) := by
  obtain ⟨_,M,hM⟩ := hD
  refine ⟨Matrix.mul_one _,M.map σ,?_⟩
  have h := congrArg (fun A : Matrix (X × Y) Z J => A.map σ) hM
  simpa only [Matrix.map_mul,pair_map σ,
    Matrix.map_one _ (map_zero σ) (map_one σ)] using h

private theorem supported_map_same (F : Matrix (X × Y) Z Ω) (σ : Ω ≃+* Ω)
    (hF : F.map σ = F) {D : Matrix X X Ω} (hD : Supported F 1 D) :
    Supported F 1 (D.map σ) :=
  hF ▸ supported_map_one F σ.toRingHom hD

def transportRingEquiv (F : Matrix (X × Y) Z Ω) (σ : Ω ≃+* Ω) (hF : F.map σ = F) :
    transportAlgebra F ≃+* transportAlgebra F where
  toFun a := ⟨a.val.map σ,supported_map_same F σ hF a.property⟩
  invFun a := ⟨a.val.map σ.symm,supported_map_same F σ.symm
    (Matrix.ext fun i j => σ.injective
      (by rw [Matrix.map_apply,σ.apply_symm_apply]; exact (congrFun (congrFun hF i) j).symm)) a.property⟩
  left_inv a := Subtype.ext (Matrix.ext fun i j => σ.symm_apply_apply _)
  right_inv a := Subtype.ext (Matrix.ext fun i j => σ.apply_symm_apply _)
  map_mul' a b := Subtype.ext (by
    change (a.val * b.val).map σ.toRingHom = _
    rw [Matrix.map_mul]
    rfl)
  map_add' _ _ := Subtype.ext (Matrix.ext fun _ _ => map_add σ _ _)

variable [Fintype I] [Fintype K] [Algebra K Ω] [IsAlgClosed Ω]
  {L : Type} [Field L] [Fintype L] [Algebra K L]

theorem descend_idempotents (θ : L →ₐ[K] Ω) (F : Matrix (X × Y) Z K) {m : ℕ}
    (hm : Fintype.card I ≤ m) (hdeg : m.factorial ∣ Module.finrank K L)
    {B : I → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] [∀ i, Nonempty (B i)]
    (e : transportAlgebra (F.map (algebraMap K Ω)) ≃ₐ[Ω] ∀ i, Matrix (B i) (B i) Ω) :
    ∃ E : I → Matrix X X L, ∀ i,
      (E i).map θ.toRingHom = (e.symm (Pi.single i 1)).val := by
  let f := System.frob K Ω
  let σ : Ω ≃+* Ω := RingEquiv.ofBijective f ⟨f.injective,
    fun z => IsAlgClosed.exists_pow_nat_eq z Fintype.card_pos⟩
  let G := F.map (algebraMap K Ω)
  have g : G.map σ = G := Matrix.ext fun _ _ => (FiniteField.frobeniusAlgHom K Ω).commutes _
  obtain ⟨p,hp⟩ := permutes_idempotents e (transportRingEquiv G σ g)
  obtain ⟨v,hv⟩ := Extension.permuted θ.toRingHom hm hdeg
    (fun i (xy : X × X) => (e.symm (Pi.single i 1)).val xy.1 xy.2) p
    (fun i xy => congrArg (fun z : transportAlgebra G => z.val xy.1 xy.2) (hp i))
  exact ⟨fun i => Matrix.of (fun x y => v i (x,y)),fun i => Matrix.ext fun x y => hv i (x,y)⟩

variable [Fintype Z] {F : Matrix (X × Y) Z K} {G : Matrix Z (X × Y) K}
  {T : Matrix X X K} {Q : Matrix (X × X) (X × X) K}

omit [Fintype I] [Fintype K] [IsAlgClosed Ω] [Fintype Z] in
theorem center_fixed_of_projected_idempotents (h : Projection (Supported F 1) Q) (θ : L →ₐ[K] Ω)
    {B : I → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] [∀ i, Nonempty (B i)]
    (e : transportAlgebra (F.map (algebraMap K Ω)) ≃ₐ[Ω] ∀ i, Matrix (B i) (B i) Ω)
    (E : I → Matrix X X L) (hE : ∀ i,
      (E i).map θ.toRingHom = (e.symm (Pi.single i 1)).val)
    (z : transportAlgebra (F.map (algebraMap K L))) (hz : ∀ a, Commute z a) :
    z ^ Fintype.card L = z := by
  let φ := θ.toRingHom
  have hf : (F.map (algebraMap K L)).map φ = F.map (algebraMap K Ω) :=
    Matrix.ext fun _ _ => θ.commutes _
  have hl := h.base_change (L := L)
  rw [Matrix.map_one (algebraMap K L) (map_zero _) (map_one _)] at hl
  have hm : Supported (F.map (algebraMap K Ω)) 1 (z.val.map φ) := by
    exact hf ▸ supported_map_one _ φ z.property
  let y : transportAlgebra (F.map (algebraMap K Ω)) := ⟨z.val.map φ,hm⟩
  have hy (a : transportAlgebra (F.map (algebraMap K Ω))) : Commute (e y) (e a) := by
    have c := hl.center_map_hom φ z hz
    rw [hf] at c
    exact (show Commute y a from Subtype.ext (c a).eq).map e
  have he (i : I) : ∃ c : L, Matrix.scalar (B i) (φ c) = e y i := by
    obtain ⟨cΩ,hcΩ⟩ := central_component (e y) (fun z => by rw [← e.apply_symm_apply z]; exact hy _) i
    let a : transportAlgebra (F.map (algebraMap K Ω)) := e.symm (Pi.single i 1)
    have ha : a ≠ 0 := fun h => (centralAtom_single (K := Ω) (B := B) i).2.2.1
      ((e.apply_symm_apply _).symm.trans ((congrArg e h).trans (map_zero e)))
    have hzE : E i ≠ 0 := fun h => ha (Subtype.ext (by
      rw [← hE i,h,Matrix.map_zero _ (map_zero _)]
      rfl))
    have hmul : y * a = cΩ • a := by
      apply e.injective
      rw [map_mul,map_smul,e.apply_symm_apply]
      funext j
      change e y j * (Pi.single i (1 : Matrix (B i) (B i) Ω) :
        ∀ k, Matrix (B k) (B k) Ω) j = _
      by_cases hj : j = i
      · subst j
        rw [Pi.single_eq_same,mul_one,← hcΩ]
        simp [Matrix.scalar_apply,Matrix.smul_one_eq_diagonal]
      · simp [Pi.single_eq_of_ne hj]
    obtain ⟨r,hr⟩ := Function.ne_iff.mp hzE
    obtain ⟨s,hs⟩ := Function.ne_iff.mp hr
    have hread : φ ((z.val * E i) r s) = cΩ * φ (E i r s) := by
      have hp := congrArg (fun u : transportAlgebra (F.map (algebraMap K Ω)) => u.val r s) hmul
      change ((z.val.map φ) * a.val) r s = cΩ * a.val r s at hp
      rw [← hE i,← Matrix.map_mul] at hp
      exact hp
    let c := ((z.val * E i) r s) / (E i r s)
    have hc : φ c = cΩ := by
      rw [map_div₀,hread,mul_div_cancel_right₀ _ ((map_ne_zero φ).mpr hs)]
    exact ⟨c,by rwa [hc]⟩
  have hpow : y ^ Fintype.card L = y := by
    apply e.injective
    rw [map_pow]
    funext i
    obtain ⟨c,hc⟩ := he i
    change (e y i) ^ Fintype.card L = e y i
    rw [← hc,← map_pow,← map_pow, FiniteField.pow_card]
  apply Subtype.ext
  apply Matrix.ext
  intro r s
  apply φ.injective
  have ht := congrArg (fun a : transportAlgebra (F.map (algebraMap K Ω)) => a.val r s) hpow
  change ((z.val.map φ) ^ Fintype.card L) r s = φ (z.val r s) at ht
  rw [← Matrix.map_pow] at ht
  exact ht

omit [Fintype I] [Fintype K] [IsAlgClosed Ω] in
theorem Record.center_fixed_of_idempotents (h : Record F G T 1 Q) (θ : L →ₐ[K] Ω)
    {B : I → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] [∀ i, Nonempty (B i)]
    (e : transportAlgebra (F.map (algebraMap K Ω)) ≃ₐ[Ω] ∀ i, Matrix (B i) (B i) Ω)
    (E : I → Matrix X X L) (hE : ∀ i,
      (E i).map θ.toRingHom = (e.symm (Pi.single i 1)).val)
    (z : transportAlgebra (F.map (algebraMap K L))) (hz : ∀ a, Commute z a) :
    z ^ Fintype.card L = z :=
  center_fixed_of_projected_idempotents h.projected θ e E hE z hz

end Holant.Oracle.Chart.Transfer
