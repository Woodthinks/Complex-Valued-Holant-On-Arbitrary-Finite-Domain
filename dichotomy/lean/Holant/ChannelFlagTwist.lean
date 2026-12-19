import Holant.ChannelFlagSemilinear

/-!
# Automorphisms of quantitative tests

An automorphism of the coordinate field preserving the tensor and the
family of bad limits carries the entire convex test to itself.
The test therefore admits a simultaneously invariant point.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Packed

open Module Finset
open scoped Classical

variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

open Physical (Group)

namespace Powers

variable {L : Type} [Field L]


variable {n : ℕ} {S : Set (Tensor K C D)} {f : Tensor K C D} {w : C → D → ℝ} {r : ℝ}
    (ρ : K →+* K) (hS : ∀ t ∈ S, lift ρ t ∈ S)

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem tensor_lift (n : ℕ) (f : Tensor K C D) :
    tensor n (lift ρ f) = fun a => ρ (tensor n f a) := by
  funext a
  simp only [tensor,lift,map_prod]

include hS in
theorem space_lift {z : Layer K C D n} (h : z ∈ space n S) :
    (fun a => ρ (z a)) ∈ space n S := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t,ht,g,rfl⟩ := hx
    apply Submodule.subset_span
    exact ⟨lift ρ t,hS t ht,extend ρ g,by rw [act_lift,tensor_lift]⟩
  | zero => simp; exact (space n S).zero_mem
  | add u v _ _ hu hv =>
    simpa only [Pi.add_apply,map_add] using! (space n S).add_mem hu hv
  | smul c u _ hu =>
    simpa only [Pi.smul_apply,smul_eq_mul,map_mul] using! (space n S).smul_mem (ρ c) hu

include hS in
theorem Active.lifted (h : Active n S f w r) : Active n S (lift ρ f) w r := by
  obtain ⟨hf,z,hz,hl⟩ := h
  refine ⟨(safe_lift _ _ _).mpr hf,_,space_lift ρ hS hz,fun a ha => hl a ?_⟩
  rw [tensor_lift] at ha
  exact fun e => ha (by rw [Pi.sub_apply,← map_sub,← Pi.sub_apply,e,map_zero])

variable (φ : L →+* K) (σ : L ≃+* L)

include hS in
theorem patch_stable (hf : lift ρ f = f) (he : ∀ z, ρ (φ z) = φ (σ z))
    {x : Point L C D} (hx : x ∈ patch φ n S f r) :
    (fun c => twist σ (x c)) ∈ patch φ n S f r := by
  obtain ⟨b,hb,ha⟩ := hx
  let d := fun c => pushed σ.toRingHom (b c)
  have e : extend ρ (extend φ (changeOf b)) = extend φ (changeOf d) := by
    funext c
    apply Units.ext
    ext i j
    change ρ (φ ((matrix (b c)).val i j)) = φ ((matrix (pushed σ.toRingHom (b c))).val i j)
    rw [matrix_pushed,he]
    rfl
  have e' : reading (fun c => twist σ (x c)) d = reading x b :=
    funext fun _ => funext fun _ => twist_reading σ _ _ _
  refine ⟨d,fun c => twist_adapted σ (hb c),?_⟩
  have hh := ha.lifted ρ hS
  rw [← act_lift,e,hf] at hh
  rw [e']
  exact hh

def neutral : Flag L (D → L) where
  ht v := if v = 0 then -2 else 0
  zero := by simp
  lower v hv := by simp [hv]
  upper v := by split <;> norm_num
  add v w := by
    by_cases hv : v = 0
    · simp [hv]
    simp only [ite_eq_right hv]
    exact le_trans (by split <;> norm_num : (if v+w = 0 then (-2 : ℝ) else 0) ≤ 0) (le_max_left _ _)
  smul a v := by
    by_cases hv : v = 0
    · simp [hv]
    rw [ite_eq_right hv]
    split <;> norm_num

omit [DecidableEq D] in
theorem twist_neutral : twist σ (neutral (D := D)) = neutral := by
  ext v
  have e : coords σ.symm.toRingHom v = 0 ↔ v = 0 := by
    constructor
    · exact fun h => funext fun i => σ.symm.injective ((congrFun h i).trans (map_zero σ.symm).symm)
    · rintro rfl
      ext
      simp [coords]
  simp only [twist,restrictFlag,neutral,e]

variable [Finite L]

omit [DecidableEq C] [DecidableEq D] in
theorem invariant_point {R : Set (Point L C D)} (hc : Region R) (hn : R.Nonempty) :
    ∃ x ∈ R, ∀ σ : L ≃+* L, (fun c => twist σ (x c)) ∈ R → ∀ c, twist σ (x c) = x c := by
  let o : Point L C D := fun _ => neutral
  obtain ⟨x,hx,h⟩ := hc.project hn o
  refine ⟨x,hx,fun σ hy => ?_⟩
  let y : Point L C D := fun c => twist σ (x c)
  have he : distSq y o = distSq x o := by
    convert twist_dist σ x o using 2
    exact funext fun c => (twist_neutral σ).symm
  have hd : y = x := distSq_zero (le_antisymm (by
    rw [distSq_comm y x]
    have e := h y hy
    rw [distSq_comm o y,he] at e
    linarith) (distSq_nonneg _ _))
  exact congrFun hd


end Powers

end Packed

end Holant.Channel.Filtration