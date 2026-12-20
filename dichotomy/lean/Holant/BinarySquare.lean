import Holant.BinaryAlphabet

/-! A test for a single odd label. Take two copies with disjoint
positions. If a matching factors their product, restricting the second
copy at one nonzero entry leaves only unary and binary factors on the
first copy. No gadget for pinning a colour is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.BinaryFactors
open Structure
open scoped Classical
variable {A D J : Type} [Fintype A] {n : ℕ}

private theorem scaled [Fintype J] (p : A → J) (g : J → (A → D) → ℂ) (c : ℂ)
    (hs : Short p) (hl : Local p g) {f : (A → D) → ℂ}
    (hf : ∀ x, f x = c * ∏ j, g j x) : Factored f := by
  refine ⟨Option J,inferInstance,some ∘ p,fun i => i.elim (fun _ => c) g,?_,?_,?_⟩
  · rintro (_ | j)
    · simp
    · simpa [Fintype.card_subtype] using hs j
  · rintro (_ | j) x y e
    · rfl
    · exact hl j x y (fun a ha => e a (congrArg some ha))
  intro x
  rw [Fintype.prod_option]
  exact hf x

theorem factored_zero : Factored (0 : (A → D) → ℂ) := by
  apply scaled (id : A → A) (fun _ _ => 1) 0
  · intro j
    simp
  · exact fun _ _ _ _ => rfl
  · simp

theorem factored_of_pairing {f : Tensor D n} (hp : Pairing f) : Factored f := by
  obtain ⟨_,p,hp,c,g,hg,hf⟩ := hp
  apply scaled p g c _ _ hf
  · intro j
    simpa only [Fintype.card_subtype,block] using (hp j).le
  · exact fun j x y e => hg j x y fun a ha => e a (mem_block.mp ha)

abbrev Twice (n : ℕ) := Σ _ : Bool, Fin n

def squareOrder (n : ℕ) : Twice n ≃ Fin (n+n) :=
  Fintype.equivOfCardEq (by simp [Twice,Fintype.card_sigma,two_mul])

def square (f : Tensor D n) : Tensor D (n+n) :=
  fun x => ∏ b : Bool, f (fun i => x (squareOrder n ⟨b,i⟩))

private def fill (u x : Fin n → D) (b : Twice n) : D :=
  if b.1 then u b.2 else x b.2

private theorem square_at (f : Tensor D n) (x u : Fin n → D) :
    square f (fill u x ∘ (squareOrder n).symm) = f u * f x := by
  simp only [square,Fintype.prod_bool,Function.comp_apply,Equiv.symm_apply_apply,fill,
    Bool.false_eq_true,↓reduceIte]

theorem square_nonzero {f : Tensor D n} (h : f ≠ 0) : square f ≠ 0 := by
  obtain ⟨u,hu⟩ := Function.ne_iff.mp h
  intro e
  exact mul_ne_zero hu hu ((square_at f u u).symm.trans (congrFun e _))

theorem factored_of_square {f : Tensor D n} (h : Pairing (square f)) : Factored f := by
  by_cases hf : f = 0
  · exact hf.symm ▸ factored_zero
  obtain ⟨u,hu⟩ := Function.ne_iff.mp hf
  change f u ≠ 0 at hu
  obtain ⟨J,fin,p,g,hs,hl,val⟩ := (factored_of_pairing h).rename (squareOrder n).symm
  let q := fun i => p ⟨false,i⟩
  apply scaled q (fun j x => g j (fill u x)) (f u)⁻¹
  · intro j
    let put : {i // q i = j} → {b // p b = j} := fun i => ⟨⟨false,i.val⟩,i.property⟩
    apply (Fintype.card_le_of_injective put _).trans (hs j)
    exact fun a b e => Subtype.ext (congrArg (fun z => z.val.2) e)
  · intro j x y e
    refine hl j _ _ ?_
    rintro ⟨b,i⟩ hi
    cases b
    · exact e i hi
    · rfl
  intro x
  rw [← val]
  exact ((congrArg ((f u)⁻¹ * ·) (square_at f x u)).trans (inv_mul_cancel_left₀ hu _)).symm

end Holant.BinaryFactors
