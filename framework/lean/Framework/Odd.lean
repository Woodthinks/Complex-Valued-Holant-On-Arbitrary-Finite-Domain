import Framework.Bundles

/-! Even boundaries admit a global pairing of all odd vertices. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Framework.Parity
variable {I V U D E B R : Type} {r : I → ℕ}

theorem odd_count [Fintype V] [Fintype E] [Fintype B]
    (G : Wiring r V E B) (he : Even (Fintype.card B)) :
    Even (Fintype.card {i : V // ¬Even (r (G.label i))}) := by
  have eq : Even (∑ i, r (G.label i)) := by
    rw [G.handshake]
    exact Even.add (even_two.mul_left _) he
  have h : Even (∑ i, (r (G.label i) + if ¬Even (r (G.label i)) then 1 else 0)) := by
    refine Finset.even_sum _ fun i _ => ?_
    by_cases h : Even (r (G.label i)) <;> simp [h,Nat.even_add_one]
  rw [Finset.sum_add_distrib, Nat.even_add] at h
  rw [Fintype.card_subtype,Finset.card_filter]
  exact h.mp eq

theorem grouping [Fintype V] [Fintype E] [Fintype B]
    (G : Wiring r V E B) (he : Even (Fintype.card B)) :
    ∃ (U : Type) (_ : Fintype U), Nonempty (Grouping G U) := by
  let P (v : V) := Even (r (G.label v))
  let S := {v : V // P v}
  let Z := {v : V // ¬P v}
  have ev : Even (Fintype.card Z) := odd_count G he
  obtain ⟨n,hn⟩ := ev
  let U := S ⊕ Fin n
  let m : U → ℕ := Sum.elim (fun _ => 1) (fun _ => 2)
  let e : (Σ _ : Fin n, Fin 2) ≃ Z :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma,hn,mul_two])
  let a : (Σ u : U, Fin (m u)) ≃ V :=
    (Equiv.sumSigmaDistrib (fun u => Fin (m u))).trans
      ((Equiv.sumCongr (Equiv.sigmaUnique S (fun _ => Fin 1)) e).trans (Equiv.sumCompl P))
  refine ⟨U,inferInstance,⟨m,a,?_⟩⟩
  rintro (v|k)
  · exact Or.inl ⟨rfl, fun _ => v.property⟩
  · exact Or.inr ⟨rfl, fun j => (e ⟨k,j⟩).property⟩

variable [CommSemiring R] [Fintype D]

def Actual (f : (i : I) → (Fin (r i) → D) → R) (t : (B → D) → R) : Prop :=
  ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E) (G : Wiring r V E B),
    G.eval f = t

/-- Lemma on odd labels. This equivalence is at the ordinary level and
holds simultaneously for all boundary values, before taking any span. -/
theorem ordinary [Fintype B] (he : Even (Fintype.card B))
    (f : (i : I) → (Fin (r i) → D) → R) (t : (B → D) → R) :
    Actual f t ↔ Actual (table f) t := by
  constructor
  · rintro ⟨V,E,hV,hE,dE,G,rfl⟩
    obtain ⟨U,hU,⟨g⟩⟩ := grouping G he
    exact ⟨U,E,hU,hE,dE,g.pack,funext fun b => g.pack_eval f b⟩
  · rintro ⟨U,E,hU,hE,dE,H,rfl⟩
    exact ⟨Parts H.label,E,inferInstance,hE,dE,expand H,funext fun b => expand_eval H f b⟩

theorem vertex_bounds [Fintype U] (H : Wiring (arity (r := r)) U E B) :
    Fintype.card U ≤ Fintype.card (Parts H.label) ∧
    Fintype.card (Parts H.label) ≤ 2 * Fintype.card U := by
  have h (i : U) : 1 ≤ (H.label i).size ∧ (H.label i).size ≤ 2 := by
    rcases (H.label i).valid with ⟨a,_⟩|⟨a,_⟩ <;> omega
  simp only [Parts,Fintype.card_sigma,Fintype.card_fin]
  constructor
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).1)
  · simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2)

end Holant.Framework.Parity
