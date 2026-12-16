import Holant.Detect
import Holant.Sample
import Holant.FiniteLayers
import Holant.PowerSupply
import Holant.WordMatrix

/-! Finite generation up to the scalar-saturated matrix closure over a
fixed number field. No Jordan parametrization is needed. We use a
principal open neighbourhood of the identity on which every sampling
period is harmless at the finitely many defining tensor degrees. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Interpolation

open Matrix Module
variable {G D : Type} [Group G] [Fintype D] [DecidableEq D]
variable (R : G →* Matrix D D ℂ)

def point (g : G) := tab (R g)

theorem point_regular : BiRegular (point R) := by
  constructor
  · intro g
    exact ⟨fun v => tab (R g * mat v),regular_left _,fun x => by simp [point]⟩
  · intro g
    exact ⟨fun v => tab (mat v * R g),regular_right _,fun x => by simp [point]⟩

def layerAction (n : ℕ) (g : G) : Module.End ℂ ((Fin n → D × D) → ℂ) :=
  (tensor n (liftLeft D (R g))).toLin'

theorem layer_injective (n : ℕ) (g : G) : Function.Injective (layerAction R n g) := by
  have h : Function.LeftInverse (layerAction R n g⁻¹) (layerAction R n g) := by
    intro x
    change tensor n (liftLeft D (R g⁻¹)) *ᵥ (tensor n (liftLeft D (R g)) *ᵥ x) = x
    rw [Matrix.mulVec_mulVec,← tensor_mul,← left_mul,← map_mul,inv_mul_cancel,map_one,
      left_one,tensor_one,one_mulVec]
  exact h.injective

theorem layer_action (n : ℕ) (g x : G) :
    layerAction R n g (power n (point R x)) = power n (point R (g*x)) := by
  change tensor n (liftLeft D (R g)) *ᵥ power n (tab (R x)) = _
  rw [tensor_action,left_action,point,map_mul]

theorem layer_orbit (n : ℕ) (g : G) (k : ℕ) :
    (layerAction R n g ^ k) (power n (point R 1)) = power n (point R (g^k)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',End.mul_apply,ih,layer_action,pow_succ']

theorem layer_sample {n r : ℕ} (g : G) (hr : 0 < r)
    (he : Orbit.Separated (layerAction R n g) r)
    {S : Set (D × D → ℂ)} (h : ∀ k : ℕ, point R ((g^r)^k) ∈ cone S) :
    power n (point R g) ∈ layer S n := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := layer S n),
    Submodule.mem_dualCoannihilator]
  intro L hL
  let T := layerAction R n g
  let u := power n (point R 1)
  have hs : ∀ k : ℕ, L (((T^r)^k) u) = 0 := by
    intro k
    unfold T u
    rw [← pow_mul,layer_orbit,pow_mul]
    exact (Submodule.mem_dualAnnihilator L).mp hL _ (power_mem_layer (h k) n)
  have e := Orbit.sampled_transfer he (layer_injective R n g) hr u L hs 1
  unfold u at e
  rwa [layer_orbit,pow_one] at e

variable (K : Type) [Field K] [CharZero K]

def layerGate (n : ℕ) (v : D × D → ℂ) :=
  Orbit.gate (Orders.exponent K (Fintype.card (Fin n → D × D))) (tensor n (liftLeft D (mat v)))

theorem layerGate_regular (n : ℕ) : Regular (layerGate (D := D) K n) :=
  Orbit.gate_regular _ (regular_tensor _ (regular_matrix (fun i j => Regular.var (i,j))))

theorem layerGate_one (n : ℕ) : layerGate K n (point R 1) ≠ 0 := by
  rw [layerGate,point,mat_tab,map_one,left_one,tensor_one]
  exact Orbit.gate_one _

variable [Algebra K ℂ] [FiniteDimensional ℚ K]

def DefinedOver : Prop := ∀ x, ∃ A : Matrix D D K, A.map (algebraMap K ℂ) = R x

theorem layer_gate_separated (h : DefinedOver R K) (g : G) {n r : ℕ}
    (hg : layerGate K n (point R g) ≠ 0) (hr : 0 < r) :
    Orbit.Separated (layerAction R n g) r := by
  obtain ⟨A,ha⟩ := h g
  have e : (tensor n (liftLeft D A)).map (algebraMap K ℂ) = tensor n (liftLeft D (R g)) := by
    rw [tensor_map,left_map,ha]
  have hi := layer_injective R n g
  rw [layerGate,point,mat_tab,← e] at hg
  unfold layerAction at hi ⊢
  rw [← e] at hi ⊢
  exact Orbit.gate_separates _ hg hi hr

theorem local_supply (h : DefinedOver R K) :
    ∃ (s : Finset G) (f : (D × D → ℂ) → ℂ), Regular f ∧ f (point R 1) ≠ 0 ∧
      ∀ x : G, f (point R x) ≠ 0 →
        point R x ∈ cone (point R '' (Subgroup.closure (s : Set G) : Set G)) := by
  obtain ⟨s,hp⟩ := powers_supply (point_regular R)
  obtain ⟨t,ht⟩ := finite_layers (point R '' (Subgroup.closure (s : Set G) : Set G))
  refine ⟨s,fun v => ∏ i : t, layerGate K i v,
    Regular.prod (fun i => layerGate_regular _ _),
    Finset.prod_ne_zero_iff.mpr (fun i _ => layerGate_one _ _ _),fun x hx => ?_⟩
  rw [ht]
  intro n hn
  obtain ⟨r,hr,hx'⟩ := hp x
  have hne : layerGate K n (point R x) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hx) ⟨n,hn⟩ (Finset.mem_univ _)
  apply layer_sample R x hr (layer_gate_separated R K h x hne hr)
  intro k
  unfold cone
  apply hull_mono _ (hx' k)
  exact fun v hv => ⟨1,v,hv,one_smul ℂ v⟩

theorem finite_group_supply (h : DefinedOver R K) :
    ∃ s : Finset G, ∀ x : G, point R x ∈ cone (point R '' (Subgroup.closure (s : Set G) : Set G)) := by
  classical
  obtain ⟨s,f,hf,he,hh⟩ := local_supply R K h
  let d (y : G) (v : D × D → ℂ) := tab (R y⁻¹ * mat v)
  have e (y x : G) : d y (point R x) = point R (y⁻¹*x) := by simp [d,point]
  have hr (y : G) : Regular (fun v => f (d y v)) := hf.comp (regular_left _)
  have hn (y : G) : f (d y (point R y)) ≠ 0 := by rw [e,inv_mul_cancel]; exact he
  obtain ⟨u,hu⟩ := dense_open_cover (point R) (fun y v => f (d y v)) hr hn
  refine ⟨u ∪ s,fun x => ?_⟩
  obtain ⟨y,hy,hxy⟩ := hu x
  rw [e] at hxy
  have hv := hh _ hxy
  have hx : tab (R y * mat (point R (y⁻¹*x))) = point R x := by
    simp [point,← map_mul]
  rw [← hx]
  apply cone_substitution (f := fun v => tab (R y * mat v)) (regular_left _) _ _ hv
  · intro v _ a
    refine ⟨a,?_⟩
    change tab (R y * (a • mat v)) = _
    rw [Matrix.mul_smul]
    rfl
  · rintro _ ⟨g,hg,rfl⟩
    apply subset_cone
    refine ⟨y*g,?_,by simp [point]⟩
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (Finset.mem_union_left _ hy))
      (Subgroup.closure_mono (Finset.coe_subset.mpr Finset.subset_union_right) hg)

end Holant.Interpolation
