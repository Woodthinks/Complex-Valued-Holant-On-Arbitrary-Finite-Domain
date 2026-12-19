import Holant.ChannelVariation
import Holant.Replicas

/-! Synchronized ket/bra tests. Index the mixed tensor by six linear
functionals so that a one-occurrence change is just precomposition. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Finset
open scoped Classical
variable {V W X : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]
  {S : Set V} {T : Set W} {x : V} {y : W}

abbrev Probe (V : Type) [AddCommGroup V] [Module ℂ V] :=
  (Fin 3 → V →ₗ[ℂ] ℂ) × (Fin 3 → V →ₗ[ℂ] ℂ)

def moment (x : V) (p : Probe V) : ℂ := ∏ i, p.1 i x * star (p.2 i x)

def space (S : Set V) := Submodule.span ℂ (moment '' S)

def Has (S : Set V) (x : V) : Prop := moment x ∈ space S

theorem has (h : x ∈ S) : Has S x := Submodule.subset_span ⟨x,h,rfl⟩

theorem Has.lift (h : Has S x) (f : Probe W → Probe V)
    (hy : ∀ p, moment y p = moment x (f p))
    (hs : ∀ a ∈ S, (fun p => moment a (f p)) ∈ space T) :
    Has T y := by
  unfold Has
  rw [funext hy]
  let F : (Probe V → ℂ) →ₗ[ℂ] (Probe W → ℂ) :=
    { toFun := fun g => g ∘ f
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply (show space S ≤ (space T).comap F from ?_) h
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  exact hs a ha

theorem Has.linear (h : Has S x) (f : V →ₗ[ℂ] W)
    (hs : ∀ a ∈ S, Has T (f a)) : Has T (f x) :=
  h.lift (fun p => (fun i => (p.1 i).comp f, fun i => (p.2 i).comp f))
    (fun _ => rfl) hs

theorem Has.close {U : Set V} (h : Has S x) (hs : ∀ a ∈ S, Has U a) : Has U x :=
  h.linear LinearMap.id hs

theorem Has.test (h : Has S x) (L : (Probe V → ℂ) →ₗ[ℂ] ℂ)
    (hs : ∀ a ∈ S, L (moment a) = 0) : L (moment x) = 0 := by
  have he : space S ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    exact hs a ha
  exact he h

theorem Has.scale (h : Has S x) (a : ℂ) : Has S (a • x) := by
  have he : moment (a • x) = ((a * star a)^3) • moment x := by
    funext p
    simp only [moment,map_smul,smul_eq_mul,star_mul,Pi.smul_apply,Fin.prod_univ_three]
    ring
  rw [Has,he]
  exact (space S).smul_mem _ h

theorem Has.zero (S : Set V) : Has S (0 : V) := by
  have he : moment (0 : V) = 0 := by funext p; simp [moment]
  rw [Has,he]
  exact Submodule.zero_mem _

def dualTest (f : V → W) (ha : ∀ a b, f (a+b) = f a + f b)
    (hm : ∀ (t : ℂ) a, f (t • a) = star t • f a) (ℓ : W →ₗ[ℂ] ℂ) : V →ₗ[ℂ] ℂ :=
  { toFun := fun a => star (ℓ (f a))
    map_add' := by intros; simp [ha]
    map_smul' := by intros; simp [hm,mul_comm] }

theorem Has.anti (h : Has S x) (f : V → W) (ha : ∀ a b, f (a+b) = f a + f b)
    (hm : ∀ (t : ℂ) a, f (t • a) = star t • f a)
    (hs : ∀ a ∈ S, Has T (f a)) : Has T (f x) := by
  let u := fun p : Probe W => (fun i => dualTest f ha hm (p.2 i),
    fun i => dualTest f ha hm (p.1 i))
  have he (a : V) (p : Probe W) : moment (f a) p = moment a (u p) := by
    apply prod_congr rfl
    intro i _
    change _ = star (p.2 i (f a)) * star (star (p.1 i (f a)))
    rw [star_star,mul_comm]
  apply h.lift u (he x)
  intro a ha'
  rw [← funext (he a)]
  exact hs a ha'

end Holant.Six
