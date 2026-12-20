import Holant.BinaryFactors

/-! Vertex products retain a partition of their ports into small factors.
Renumbering ports and conjugating all entries preserve the partition. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Holant.BinaryFactors
open scoped Classical
open Structure

variable {D A B : Type} [Fintype A] [Fintype B]

theorem Factored.rename {f : (A → D) → ℂ} (h : Factored f) (e : A ≃ B) :
    Factored (fun x : B → D => f (x ∘ e)) := by
  obtain ⟨J,fin,p,g,short,here,eq⟩ := h
  let q := p ∘ e.symm
  refine ⟨J,fin,q,fun j x => g j (x ∘ e),?_,?_,fun x => eq (x ∘ e)⟩
  · intro j
    let map : {b // q b = j} → {a // p a = j} := fun b => ⟨e.symm b.val,b.property⟩
    exact (Fintype.card_le_of_injective map
      (fun _ _ he => Subtype.ext (e.symm.injective (congrArg Subtype.val he)))).trans (short j)
  intro j x y agree
  apply here
  exact fun a ha => agree (e a) (by simpa [q] using ha)

theorem Factored.conj {f : (A → D) → ℂ} (h : Factored f) :
    Factored (fun x => star (f x)) := by
  obtain ⟨J,fin,p,g,short,here,eq⟩ := h
  refine ⟨J,fin,p,fun j x => star (g j x),short,fun j x y e => congrArg star (here j x y e),?_⟩
  intro x
  dsimp only
  rw [eq,star_prod]

private theorem network_card_bound {T : Type} {a b : Fintype T} (h : @Fintype.card T a ≤ 2) :
    @Fintype.card T b ≤ 2 := by
  cases Subsingleton.elim a b
  exact h

theorem short_factor (f : (A → D) → ℂ) (h : Fintype.card A ≤ 2) : Factored f := by
  refine ⟨Unit,inferInstance,fun _ => (),fun _ => f,fun _ => ?_,?_,fun _ => ?_⟩
  · exact network_card_bound ((Fintype.card_subtype_le _).trans h)
  · rintro ⟨⟩ x y e
    exact congrArg f (funext fun a => e a rfl)
  · rw [Fintype.prod_unique]

variable {I : A → Type} [∀ v,Fintype (I v)]

theorem factored_product (f : ∀ v, (I v → D) → ℂ) (h : ∀ v, Factored (f v)) :
    Factored (fun x : (Σ v, I v) → D => ∏ v, f v (fun j => x ⟨v,j⟩)) := by
  choose J fin p g hs hl val using h
  let _ : ∀ v, Fintype (J v) := fin
  let q : (Σ v,I v) → (Σ v,J v) := fun a => ⟨a.1,p a.1 a.2⟩
  let w (j : Σ v,J v) (x : (Σ v,I v) → D) := g j.1 j.2 (fun i => x ⟨j.1,i⟩)
  refine ⟨(Σ v,J v),inferInstance,q,w,?_,?_,?_⟩
  · rintro ⟨v,j⟩
    let put : {i // p v i = j} → {a // q a = ⟨v,j⟩} :=
      fun i => ⟨⟨v,i.val⟩,congrArg (Sigma.mk v) i.property⟩
    refine network_card_bound ((Fintype.card_le_of_surjective put ?_).trans (hs v j))
    rintro ⟨⟨u,i⟩,e⟩
    change (⟨u,p u i⟩ : Σ w,J w) = ⟨v,j⟩ at e
    cases e
    exact ⟨⟨i,rfl⟩,rfl⟩
  · rintro ⟨v,j⟩ x y e
    apply hl v
    exact fun i hi => e ⟨v,i⟩ (congrArg (Sigma.mk v) hi)
  intro x
  rw [Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun v _ => val v _

theorem paired_factors {f : Tensor D 4} (h : Pairing f) : Factored f := by
  obtain ⟨s,hs,g,k,hg,hk,eq⟩ := (pairing_four_iff f).mp h
  let p := fun i => decide (i ∈ s)
  refine ⟨Bool,inferInstance,p,fun j => if j then g else k,?_,?_,?_⟩
  · intro j
    rw [Fintype.card_subtype]
    cases j
    · have e : Finset.univ.filter (fun i => p i = false) = sᶜ := by
        ext i
        simp [p]
      rw [e,Finset.card_compl,Fintype.card_fin,hs]
    · have e : Finset.univ.filter (fun i => p i = true) = s := by
        ext i
        simp [p]
      rw [e,hs]
  · intro j x y e
    cases j
    · exact hk x y fun i hi => e i (by simpa [p] using Finset.mem_compl.mp hi)
    exact hg x y fun i hi => e i (by simpa [p] using hi)
  intro x
  rw [Fintype.prod_bool]
  exact eq x

theorem factored_weight [DecidableEq D] (T : Four D) (h : Pairing (ordered T))
    (k : Directed.Site) : Factored (Directed.weight T k) := by
  cases k with
  | wire b => exact short_factor _ (by change Fintype.card (Fin 2) ≤ 2; rw [Fintype.card_fin])
  | tensor b =>
    cases b
    · exact paired_factors h
    exact (paired_factors h).conj

end Holant.BinaryFactors
