import Framework.PathContract

/-! A product of vertex weights on disjoint pin sets is itself a product of disjoint paths. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Paths.Tile
open Matrix

variable {D A B : Type} [Fintype D] [DecidableEq D]
variable {S : Family D}

theorem change {f : (A → D) → ℂ} (h : Tile S Set.univ f) (e : A ≃ B) :
    Tile S Set.univ (fun x => f (x ∘ e)) := by
  have t := h.rename e.injective
  rw [Set.image_univ,Equiv.range_eq_univ] at t
  exact t

theorem vertices {I : A → Type} (f : ∀ a, (I a → D) → ℂ) (h : ∀ a, Tile S Set.univ (f a))
    (s : Finset A) : Tile S {a : (Σ a,I a) | a.1 ∈ s}
      (fun x => ∏ a ∈ s, f a (fun i => x ⟨a,i⟩)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show {a : (Σ a,I a) | a.1 ∈ (∅ : Finset A)}=∅ by ext; simp]
    simp only [Finset.prod_empty]
    exact .const _
  | @insert a s n ih =>
    let j : I a → (Σ b, I b) := Sigma.mk a
    have t := (h a).rename (show Function.Injective j from sigma_mk_injective)
    have e : {b : (Σ a,I a) | b.1 ∈ insert a s}=j '' Set.univ ∪ {b | b.1 ∈ s} := by
      ext ⟨b,i⟩
      simp only [Set.mem_ofPred_eq,Finset.mem_insert,Set.mem_union,Set.mem_image,Set.mem_univ,true_and]
      constructor
      · rintro (rfl|m)
        · exact Or.inl ⟨_,rfl⟩
        exact .inr m
      rintro (⟨_,e⟩|m)
      · exact .inl (congrArg Sigma.fst e.symm)
      exact .inr m
    rw [e]
    simp_rw [Finset.prod_insert n]
    apply t.times ih
    apply Set.disjoint_left.mpr
    rintro _ ⟨k,_,rfl⟩
    exact n

theorem all [Fintype A] {I : A → Type} (f : ∀ a, (I a → D) → ℂ) (h : ∀ a, Tile S Set.univ (f a)) :
    Tile S Set.univ (fun x : (Σ a, I a) → D => ∏ a, f a (fun i => x ⟨a,i⟩)) := by
  simpa using vertices f h Finset.univ

end Holant.Framework.Paths.Tile
