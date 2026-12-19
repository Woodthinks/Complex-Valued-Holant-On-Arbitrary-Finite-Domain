import Holant.ClassicalValue

/-!
# Regrouping incidences into edges

The two assignments per edge are independent inputs. Regrouping by
oriented edges is a permutation of all assignments, so a product of
edge tests can be summed by independent two-position contractions.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed

namespace Sites

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {A : Bundle C} {S : Set (Gate A D)}
  [Fintype V] [DecidableEq V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  (N : Sites S I B)

def sides : (N.Sources ⊕ N.Sources) ≃ (Σ v, I v) :=
  Equiv.ofBijective (Sum.elim (fun t => t.val) (fun t => N.σ t.val)) (by
    constructor
    · rintro (s|s) (t|t) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · change s.val = N.σ t.val at h
        have hn := (N.opposite t.val).mp (h ▸ s.property)
        exact (hn t.property).elim
      · change N.σ s.val = t.val at h
        have hn := (N.opposite s.val).mp (h.symm ▸ t.property)
        exact (hn s.property).elim
      · exact congrArg Sum.inr (Subtype.ext (N.σ.injective h))
    intro p
    by_cases h : N.source p
    · exact ⟨.inl ⟨p,h⟩,rfl⟩
    exact ⟨.inr ⟨N.σ p,(N.opposite p).mpr h⟩,N.invol p⟩)

omit [DecidableEq V] in
theorem regroup {M : Type} [CommMonoid M] (f : (Σ v, I v) → M) :
    (∏ v, ∏ i, f ⟨v,i⟩) = ∏ t : N.Sources, f t.val * f (N.σ t.val) := by
  rw [← Fintype.prod_sigma,← N.sides.prod_comp f,Fintype.prod_sum_type,Finset.prod_mul_distrib]
  rfl

abbrev Ends (t : N.Sources) := B t.val × B (N.σ t.val)

def split : Assignment I B ≃ (∀ t, N.Ends t) :=
  Equiv.ofBijective (fun x t => (row x t.val,row x (N.σ t.val))) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro x y h
      have he (p : Σ v, I v) : row x p = row y p := by
        obtain ⟨s,rfl⟩ := N.sides.surjective p
        cases s with
        | inl t => exact congrArg Prod.fst (congrFun h t)
        | inr t => exact congrArg Prod.snd (congrFun h t)
      exact funext fun v => funext fun i => he ⟨v,i⟩
    simp only [Assignment,Ends,Fintype.card_pi,Fintype.card_prod]
    exact N.regroup (fun p => Fintype.card (B p)))

theorem sum_prod (k : ∀ t, N.Ends t → ℂ) :
    (∑ x : Assignment I B, ∏ t, k t (row x t.val,row x (N.σ t.val))) =
      ∏ t, ∑ u, k t u := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv N.split _ _ (fun _ => rfl)

end Sites

end Holant.Pauli

