import Holant.Layer

/-! Simultaneous word interpolation, including an arbitrary fixed initial
return. The coefficients apply to every contraction at the same degree. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Interpolation

open Module Submodule

variable {A I J : Type}

def liftPower [Fintype I] (n : ℕ) (B : J → I → ℂ) :
    ((Fin n → I) → ℂ) →ₗ[ℂ] ((Fin n → J) → ℂ) where
  toFun z y := ∑ x : Fin n → I, (∏ i, B (y i) (x i)) * z x
  map_add' := by
    intro u v
    funext y
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro a u
    funext y
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,mul_left_comm a]

theorem liftPower_power [Fintype I] (n : ℕ) (B : J → I → ℂ) (v : I → ℂ) :
    liftPower n B (power n v) = power n (fun j => ∑ i, B j i * v i) := by
  funext y
  simp only [liftPower,power,LinearMap.coe_mk,AddHom.coe_mk,Fintype.prod_sum,
    Finset.prod_mul_distrib]

def run [Fintype I] (B : A → I → I → ℂ) (u : I → ℂ) : List A → I → ℂ
  | [] => u
  | a :: l => fun i => ∑ j, B a i j * run B u l j

theorem word_basis [Fintype I] (B : A → I → I → ℂ) (u : I → ℂ) (n : ℕ) :
    ∃ s : Finset (List A), s.card ≤ (n+1)^Fintype.card I ∧
      (∀ y ∈ s, y.length ≤ (n+1)^Fintype.card I) ∧
      layer (run B u '' (s : Set (List A))) n = layer (Set.range (run B u)) n := by
  let w := power n ∘ (run B u)
  have hstep (a : A) : ∃ L : Module.End ℂ ((Fin n → I) → ℂ), ∀ y, L (w y) = w (a :: y) :=
    ⟨liftPower n (B a),fun y => liftPower_power _ _ _⟩
  have hb : finrank ℂ (Submodule.span ℂ (Set.range w)) ≤ (n+1)^Fintype.card I := by
    dsimp only [w]
    rw [Set.range_comp]
    exact layer_bound _ _
  obtain ⟨s,hc,hl,he⟩ := short_words w hstep hb
  refine ⟨s,hc,hl,?_⟩
  simpa only [layer,reached,w,Set.range_comp,Set.image_comp] using he

theorem word_expansion [Fintype I] (B : A → I → I → ℂ) (u : I → ℂ) (n : ℕ) :
    ∃ s : Finset (List A), s.card ≤ (n+1)^Fintype.card I ∧
      (∀ y ∈ s, y.length ≤ (n+1)^Fintype.card I) ∧
      ∀ v ∈ cone (Set.range (run B u)), ∃ c : s → ℂ,
        ∑ i : s, c i • power n (run B u i) = power n v := by
  obtain ⟨s,hc,hl,he⟩ := word_basis B u n
  refine ⟨s,hc,hl,fun v hv => ?_⟩
  have h := power_mem_layer hv n
  rw [← he,layer] at h
  have e : power n '' (run B u '' (s : Set (List A))) =
      Set.range (fun i : s => power n (run B u i)) := by
    ext x
    simp
  rw [e] at h
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp h

theorem simultaneous [Fintype I] (B : A → I → I → ℂ) (u : I → ℂ) (n : ℕ) :
    ∃ s : Finset (List A), s.card ≤ (n+1)^Fintype.card I ∧
      (∀ y ∈ s, y.length ≤ (n+1)^Fintype.card I) ∧
      ∀ v ∈ cone (Set.range (run B u)), ∃ c : s → ℂ,
        ∀ L : Module.Dual ℂ ((Fin n → I) → ℂ),
          L (power n v) = ∑ i : s, c i * L (power n (run B u i)) := by
  obtain ⟨s,hc,hl,he⟩ := word_expansion B u n
  refine ⟨s,hc,hl,fun v hv => ?_⟩
  obtain ⟨c,e⟩ := he v hv
  exact ⟨c,fun L => by rw [← e,map_sum]; simp only [map_smul,smul_eq_mul]⟩

end Holant.Interpolation
