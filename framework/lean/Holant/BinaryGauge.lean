import Holant.BinaryWiring

/-! For each fixed pairing the rank-one equations are preserved by all
wire changes and by their limits. The same cut works on the entire
orbit closure, including noninvertible degenerations. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace Holant.BinaryFactors
open Structure _root_.Holant.Directed
open scoped Classical

variable {D : Type} (s : Finset (Fin 4))

private def mixPorts (x y : Port → D) : Port → D :=
  fun p => if order.symm p ∈ s then x p else y p

private theorem split_criterion (T : Four D) :
    Splits (ordered T) s ↔ ∀ x y,
      T x * T y = T (mixPorts s x y) * T (mixPorts s y x) := by
  rw [splits_iff_minors]
  constructor
  · intro h x y
    have e (u v : Port → D) :
        mix s (u ∘ order) (v ∘ order) ∘ order.symm = mixPorts s u v := by
      funext p
      simp [mix,mixPorts]
    simpa only [ordered,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,e]
      using h (x ∘ order) (y ∘ order)
  · intro h x y
    exact h (x ∘ order.symm) (y ∘ order.symm)

private def switch (z : (Port → D) × (Port → D)) :=
  (mixPorts s z.1 z.2, mixPorts s z.2 z.1)

private theorem switch_twice : Function.Involutive (switch (D := D) s) := by
  rintro ⟨x,y⟩
  apply Prod.ext <;> funext p <;>
    by_cases h : order.symm p ∈ s <;> simp [switch,mixPorts,h]

variable [Fintype D] [DecidableEq D] {T U : Four D}

private theorem kernel_pair (g : Bool → Gauge D) (x y u v : Port → D) :
    (∏ p, Gauge.kernel g p (x p) (u p)) * (∏ p, Gauge.kernel g p (y p) (v p)) =
      (∏ p, Gauge.kernel g p (mixPorts s x y p) (mixPorts s u v p)) *
        ∏ p, Gauge.kernel g p (mixPorts s y x p) (mixPorts s v u p) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases h : order.symm p ∈ s <;> simp [mixPorts,h,mul_comm]

theorem act_splits (g : Bool → Gauge D) (h : Splits (ordered T) s) :
    Splits (ordered (Gauge.act g T)) s := by
  rw [split_criterion] at h ⊢
  intro x y
  unfold Gauge.act
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
    ← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (switch_twice (D := D) s).toPerm
  rintro ⟨u,v⟩
  simp only [Function.Involutive.coe_toPerm,switch]
  rw [mul_mul_mul_comm, h u v, kernel_pair s g x y u v, mul_mul_mul_comm]

theorem closure_splits (h : Splits (ordered T) s) (lim : U ∈ closure (Gauge.orbit T)) :
    Splits (ordered U) s := by
  rw [split_criterion]
  intro x y
  have hc : IsClosed {V : Four D | V x * V y =
      V (mixPorts s x y) * V (mixPorts s y x)} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  apply closure_minimal (s := Gauge.orbit T) _ hc lim
  rintro _ ⟨g,rfl⟩
  exact (split_criterion s _).mp (act_splits s g h) x y

theorem passes_pairing [Nonempty D] (h : Pairing (ordered T)) : PassesBase T := by
  obtain ⟨cut,hs,e⟩ := (pairing_four_iff _).mp h
  intro U lim _ _
  exact ordinary ((pairing_four_iff _).mpr ⟨cut,hs,closure_splits cut e lim⟩)

end Holant.BinaryFactors
