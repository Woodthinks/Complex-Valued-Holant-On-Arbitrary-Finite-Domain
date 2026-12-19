import Holant.TransportRay

/-! A dimension bound on the number of distinct projected evaluations. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Transport.System
open LinearMap Module
open scoped RealInnerProductSpace Classical

variable {C : Type} {E : C → Type} [∀ a, NormedAddCommGroup (E a)]
    [∀ a, InnerProductSpace ℝ (E a)] [∀ a, FiniteDimensional ℝ (E a)]
    (S : System E) {a b : C}

variable {D : Type} (r : D → E a)

abbrev Probe := {x // ∃ d, S.Ray (r d) x}

def source : (Σ d, {x // S.Ray (r d) x}) → S.Probe r :=
  fun x => ⟨x.2.1,x.1,x.2.2⟩

theorem sources : Function.Surjective (S.source r) := by
  rintro ⟨x,d,hx⟩
  exact ⟨⟨d,x,hx⟩,rfl⟩

variable [Fintype D]

instance probeFinite : Finite (S.Probe r) := Finite.of_surjective _ (S.sources r)

instance probeFintype : Fintype (S.Probe r) := Fintype.ofFinite _

theorem probes_card : Fintype.card (S.Probe r) ≤ Fintype.card D * finrank ℝ (E a) := by
  refine (Fintype.card_le_of_surjective _ (S.sources r)).trans ?_
  rw [Fintype.card_sigma]
  simpa using (Finset.sum_le_sum (s := Finset.univ)
    (fun d _ => S.rays_card (r d)))

end Holant.Transport.System
