import Holant.Representative

/-! The bouquet criterion survives arbitrary scalar multiplication. In an
ordinary test, each tensor site contributes one scalar and each adjoint
site contributes its conjugate. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Directed

variable {D : Type} [Fintype D] [DecidableEq D] {T U : Four D}

private def siteFactor (a : ℂ) : Site → ℂ
  | .tensor b => if b then star a else a
  | .wire _ => 1

omit [Fintype D] in
private theorem weight_smul (a : ℂ) (s : Site) (x : Fin (arity s) → D) :
    weight (a • T) s x = siteFactor a s * weight T s x := by
  rcases s with (_ | _) | _ <;>
    simp [weight,siteFactor,Pi.smul_apply,smul_eq_mul,star_mul,mul_comm]

private theorem output_smul {p q r : ℕ} {X Y Z : Type} (g : Test p q r) (a : ℂ)
    (u : X ≃ (Fin p → D)) (v : Y ≃ (Fin q → D)) (w : Z ≃ (Fin r → D)) :
    output g (a • T) u v w = (∏ i, siteFactor a (g.graph.label i)) • output g T u v w := by
  funext x y z
  simp only [output,Wiring.eval,Wiring.term,weight_smul,Finset.prod_mul_distrib,
    Pi.smul_apply,smul_eq_mul,Finset.mul_sum]

theorem Ordinary.smul (h : Ordinary T) (a : ℂ) : Ordinary (a • T) := by
  intro p q r g X Y Z _ _ _ u v w
  rw [output_smul]
  intro x y z t
  rw [Marginal.lhs_scale,Marginal.rhs_scale,h p q r g X Y Z u v w x y z t]

omit [DecidableEq D] in
theorem Balanced.smul (h : Balanced T) (a : ℂ) : Balanced (a • T) := by
  have hl (b : Bool) (i j k l : D) : loop (a • T) b i j k l = a * loop T b i j k l := by
    cases b <;> rfl
  intro b i j
  simp only [hl,star_mul]
  have eq (x y : ℂ) : (a * x) * (star y * star a) = (a * star a) * (x * star y) := by ring
  simp only [eq,← Finset.mul_sum]
  rw [h b i j]

private theorem gauge_smul (g : Bool → Gauge D) (a : ℂ) :
    Gauge.act g (a • T) = a • Gauge.act g T := by
  funext x
  simp only [Gauge.act,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem smul_mem_orbit_closure (h : U ∈ closure (Gauge.orbit T)) (a : ℂ) :
    a • U ∈ closure (Gauge.orbit (a • T)) := by
  have mapOrbit : Set.MapsTo (fun V : Four D => a • V) (Gauge.orbit T) (Gauge.orbit (a • T)) := by
    rintro _ ⟨g,rfl⟩
    exact ⟨g,gauge_smul g a⟩
  exact mapOrbit.closure (continuous_id.const_smul a) h

theorem PassesBase.smul (h : PassesBase T) (a : ℂ) : PassesBase (a • T) := by
  obtain ⟨U, hu, hb, hz | ho⟩ := passes_iff_exists.mp h
  · subst U
    exact passes_iff_exists.mpr ⟨_, smul_mem_orbit_closure hu a, hb.smul a, .inl (smul_zero _)⟩
  exact passes_iff_exists.mpr ⟨_, smul_mem_orbit_closure hu a, hb.smul a, .inr (ho.smul a)⟩

theorem passesBase_smul_iff {a : ℂ} (ha : a ≠ 0) : PassesBase (a • T) ↔ PassesBase T :=
  ⟨fun h => by simpa only [inv_smul_smul₀ ha] using h.smul a⁻¹, fun h => h.smul a⟩

end Holant.Directed
