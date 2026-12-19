import Holant.MachinePeriodUniform

/-!
# Uniform finite extensions for all parameter values

The degree is fixed before the graph or any local chart is inspected.
The same extension realizes every tuple of parameters which admits a
solution over an algebraically closed extension, at every instance.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.System

variable {A B J : Type} [Fintype B] [Fintype J] (E : System A B J)
variable {K L Ω : Type} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
  [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

def frob (K Ω : Type) [Field K] [Fintype K] [Field Ω] [Algebra K Ω] : Ω →+* Ω :=
  (FiniteField.frobeniusAlgHom K Ω).toRingHom

omit [IsAlgClosed Ω] in
theorem frob_pow (n : ℕ) (z : Ω) :
    (frob K Ω ^ n) z = z ^ (Fintype.card K ^ n) := by
  rw [RingHom.coe_pow]
  change (fun x : Ω => x ^ Fintype.card K)^[n] z = _
  rw [pow_iterate]

omit [Fintype B] [Fintype J] in
theorem descend (a : A → K) (v : B → Ω)
    (hv : E.Holds (algebraMap K Ω ∘ a) v)
    {n : ℕ} (h : ∀ j, (frob K Ω ^ n) (v j) = v j) (d : n ∣ Module.finrank K L) :
    ∃ w : B → L, E.Holds (algebraMap K L ∘ a) w := by
  let ι : L →ₐ[K] Ω := IsAlgClosed.lift
  have g (j : B) : ∃ w : L, ι.toRingHom w = v j := by
    rw [Extension.image_iff,Module.card_eq_pow_finrank (K := K),← frob_pow]
    exact Period.multiple _ (h j) d
  choose w hw using g
  refine ⟨w,E.reflect ι.toRingHom ι.injective ?_⟩
  have h₁ : ι.toRingHom ∘ algebraMap K L ∘ a = algebraMap K Ω ∘ a :=
    funext fun t => ι.commutes (a t)
  rw [h₁,show ι.toRingHom ∘ w = v from funext hw]
  exact hv

def Sufficient {X : Type} (K : X → Type) (Ω : X → Type)
    [∀ i, Field (K i)] [∀ i, Field (Ω i)] [∀ i, Algebra (K i) (Ω i)] (n : ℕ) : Prop :=
  ∀ (i : X) (a : A → K i), (∃ v : B → Ω i, E.Holds (algebraMap (K i) (Ω i) ∘ a) v) →
    ∀ (L : Type) [Field L] [Fintype L] [Algebra (K i) L], n ∣ Module.finrank (K i) L →
      ∃ w : B → L, E.Holds (algebraMap (K i) L ∘ a) w

theorem degree {X : Type} (K : X → Type) (Ω : X → Type)
    [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, Field (Ω i)]
    [∀ i, Algebra (K i) (Ω i)] [∀ i, IsAlgClosed (Ω i)] :
    ∃ n : ℕ, 0 < n ∧ E.Sufficient K Ω n := by
  let Z := {z : (i : X) × (A → K i) //
    ∃ v : B → Ω z.1, E.Holds (algebraMap (K z.1) (Ω z.1) ∘ z.2) v}
  let c := fun z : Z => algebraMap (K z.val.1) (Ω z.val.1) ∘ z.val.2
  let F := fun z : Z => frob (K z.val.1) (Ω z.val.1)
  have hc (z : Z) (j : A) : F z (c z j) = c z j :=
    (FiniteField.frobeniusAlgHom (K z.val.1) (Ω z.val.1)).commutes _
  obtain ⟨n,hn,h⟩ := E.uniform (Ω := fun z : Z => Ω z.val.1) F c hc (fun z => z.property)
  refine ⟨n,hn,?_⟩
  intro i a ha L _ _ _ d
  obtain ⟨w,hw,g⟩ := h ⟨⟨i,a⟩,ha⟩
  exact E.descend a w hw g d

end Holant.Oracle.Chart.System
