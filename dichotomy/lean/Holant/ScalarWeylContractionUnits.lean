import Holant.QuadraticPhysicalChart
import Holant.QuadraticChartUnits
import Holant.QuadraticRegisteredUnits

/-! A paired Weyl change of coordinates preserves the exact contraction.
If both changes of basis are integral at the place, the transformed
quadratic factors retain unit coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Quadratic.Mixed.WeylNetwork
open Matrix Oracle.Chart.Weyl
open scoped Classical
attribute [local instance] portFinite portDecidable portGroup

variable {v n : ℕ} {r : Fin v → ℕ} (p : Wiring r n)
  {D G B I : Fin n → Type} [∀ e, Fintype (D e)] [∀ e, DecidableEq (D e)]
  [∀ e, Fintype (G e)] [∀ e, DecidableEq (G e)] [∀ e, AddCommGroup (G e)]
  [∀ e, AddCommGroup (B e)] [∀ e, Fintype (B e)]
  {U : ∀ e, Matrix (D e) (G e) ℂ} {V : ∀ e, Matrix (G e) (D e) ℂ}
  {P : ∀ e, Characters (G e) (B e) ℂ}
  {Q : ∀ e, I e → Matrix (D e × D e) (D e × D e) ℂ}
  {f g : ∀ a, State p D a → ℂ}
  {k : Type} [Field k] (ν : Descent.Place k)

private theorem chart_units_change {X Y : Type} [Fintype X] [decX : DecidableEq X] [Fintype Y] [AddCommGroup Y]
    {U : Matrix X Y ℂ} {V : Matrix Y X ℂ} {x : X → ℂ} {z : Y}
    (hchart : Chart (V *ᵥ x) z) (hUV : U * V = 1)
    (hU : ∀ i j, U i j ∈ ν.A ∧ star (U i j) ∈ ν.A)
    (hV : ∀ i j, V i j ∈ ν.A ∧ star (V i j) ∈ ν.A)
    (hx : ∀ j, x j ≠ 0 → ν.A.valuation (x j) = 1 ∧ ν.A.valuation (star (x j)) = 1)
    (hn : ∃ j, x j ≠ 0) :
    ∀ y, (V *ᵥ x) y ≠ 0 →
      ν.A.valuation ((V *ᵥ x) y) = 1 ∧ ν.A.valuation (star ((V *ᵥ x) y)) = 1 := by
  have hDec : decX = Classical.decEq X := Subsingleton.elim _ _
  subst decX
  have hi (i : X) : x i ∈ ν.A ∧ star (x i) ∈ ν.A := by
    by_cases h : x i = 0
    · simp [h]
    obtain ⟨h₀,h₁⟩ := hx i h
    exact ⟨(ν.A.valuation_le_one_iff _).mp h₀.le,(ν.A.valuation_le_one_iff _).mp h₁.le⟩
  obtain ⟨j,hj⟩ := hn
  obtain ⟨h₀,h₁⟩ := hx j hj
  have hh : U.map (starRingEnd ℂ) * V.map (starRingEnd ℂ) = 1 := by
    rw [← Matrix.map_mul,hUV,Matrix.map_one _ (map_zero _) (map_one _)]
  have hunit := ν.unit_coordinate_of_inverse hUV (fun i j => (hU i j).1)
    (fun i j => (hV i j).1) (fun i => (hi i).1) ⟨j,h₀⟩
  have hdual := ν.unit_coordinate_of_inverse hh
    (fun i j => (hU i j).2) (fun i j => (hV i j).2) (fun i => (hi i).2) ⟨j,h₁⟩
  have hstar : V.map (starRingEnd ℂ) *ᵥ (fun i => star (x i)) = (fun j => star ((V *ᵥ x) j)) := by
    funext i
    change (∑ j, star (V i j) * star (x j)) = star (∑ j, V i j * x j)
    simp only [star_sum,star_mul']
  rw [hstar] at hdual
  exact hchart.units_of_two_coordinates ν hunit hdual

omit [∀ e, DecidableEq (G e)] in
theorem contraction_units_of_chart
    (hUV : ∀ e, U e * V e = 1)
    (hU : ∀ e i j, U e i j ∈ ν.A ∧ star (U e i j) ∈ ν.A)
    (hV : ∀ e i j, V e i j ∈ ν.A ∧ star (V e i j) ∈ ν.A)
    (hg : ∀ e, (Fintype.card (G e) : k) ≠ 0)
    (hchart : ∀ a, ∃ z, Chart (transform p U V f a) z)
    (hn : ∀ a, ∃ t, f a t ≠ 0)
    (hf : ∀ a x, f a x ≠ 0 → ν.A.valuation (f a x) = 1 ∧ ν.A.valuation (star (f a x)) = 1)
    (hlive : eval p f ≠ 0) :
    ν.A.valuation (eval p f) = 1 ∧ ν.A.valuation (star (eval p f)) = 1 := by
  have hun (a : Fin v) : kron (out p U V a) * kron (into p U V a) = 1 := by
    rw [Oracle.Chart.Weyl.kron_mul]
    have ht (j : Fin (r a)) : out p U V a j * into p U V a j = 1 := by
      by_cases hb : (p ⟨a,j⟩).2 = true
      · simp only [out,into,hb,ite_true]
        rw [← Matrix.transpose_mul,hUV,Matrix.transpose_one]
      · simp only [out,into,hb]
        exact hUV _
    simp only [ht,Oracle.Chart.Weyl.kron_one]
  have huo (a : Fin v) (i : State p D a) (j : State p G a) :
      kron (out p U V a) i j ∈ ν.A ∧ star (kron (out p U V a) i j) ∈ ν.A := by
    have hloc (s : Fin (r a)) : out p U V a s (i s) (j s) ∈ ν.A ∧
        star (out p U V a s (i s) (j s)) ∈ ν.A := by
      unfold out
      split
      · exact hV _ _ _
      · exact hU _ _ _
    change (∏ s, out p U V a s (i s) (j s)) ∈ ν.A ∧ star (∏ s, out p U V a s (i s) (j s)) ∈ ν.A
    rw [star_prod]
    exact ⟨ν.A.prod_mem (fun s _ => (hloc s).1),ν.A.prod_mem (fun s _ => (hloc s).2)⟩
  have hvi (a : Fin v) (i : State p G a) (j : State p D a) :
      kron (into p U V a) i j ∈ ν.A ∧ star (kron (into p U V a) i j) ∈ ν.A := by
    have hloc (s : Fin (r a)) : into p U V a s (i s) (j s) ∈ ν.A ∧
        star (into p U V a s (i s) (j s)) ∈ ν.A := by
      unfold into
      split
      · exact hU _ _ _
      · exact hV _ _ _
    change (∏ s, into p U V a s (i s) (j s)) ∈ ν.A ∧ star (∏ s, into p U V a s (i s) (j s)) ∈ ν.A
    rw [star_prod]
    exact ⟨ν.A.prod_mem (fun s _ => (hloc s).1),ν.A.prod_mem (fun s _ => (hloc s).2)⟩
  have huz (a : Fin v) (x : State p G a) (hx : transform p U V f a x ≠ 0) :
      ν.A.valuation (transform p U V f a x) = 1 ∧
        ν.A.valuation (star (transform p U V f a x)) = 1 := by
    obtain ⟨j,hj⟩ := hchart a
    exact chart_units_change ν hj (hun a) (huo a) (hvi a) (hf a) (hn a) x hx
  rw [← contraction p U V hUV f] at hlive ⊢
  exact eval_units p (transform p U V f) ν hg hchart huz hlive

theorem contraction_units
    (h : ∀ e, Coordinates (Q e) (U e) (V e) (P e))
    (hU : ∀ e i j, U e i j ∈ ν.A ∧ star (U e i j) ∈ ν.A)
    (hV : ∀ e i j, V e i j ∈ ν.A ∧ star (V e i j) ∈ ν.A)
    (hg : ∀ e, (Fintype.card (G e) : k) ≠ 0)
    (norm : ∀ a, g a ⬝ᵥ f a = 1)
    (test : ∀ a, ProductTest (resolution p Q a) (f a) (g a))
    (hf : ∀ a x, f a x ≠ 0 → ν.A.valuation (f a x) = 1 ∧ ν.A.valuation (star (f a x)) = 1)
    (hlive : eval p f ≠ 0) :
    ν.A.valuation (eval p f) = 1 ∧ ν.A.valuation (star (eval p f)) = 1 := by
  have hB (e) : (Fintype.card (B e) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hchart (a : Fin v) : ∃ z, Chart (transform p U V f a) z := by
    simpa only [inv_one,one_smul] using
      quadratic_in_frames p h (s := fun _ => 1) (fun _ => one_ne_zero) hB norm test a
  have hn (a : Fin v) : ∃ t, f a t ≠ 0 := by
    by_contra! z
    have hz : f a = 0 := funext z
    have h0 := norm a
    rw [hz,dotProduct_zero] at h0
    exact zero_ne_one h0
  exact contraction_units_of_chart p ν (fun e => (h e).forward) hU hV hg hchart hn hf hlive
end Holant.Quadratic.Mixed.WeylNetwork
