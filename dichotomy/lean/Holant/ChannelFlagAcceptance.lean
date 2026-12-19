import Holant.ChannelFlagProtect
import Holant.ChannelFlagPalette

/-! One finite set of exceptions protects all local arrays over a fixed
finite complex alphabet, including every choice of weight labels. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Channel.Filtration.Local
open Finset
open scoped Classical

variable (D : Type) [Fintype D] [DecidableEq D]

theorem accept_one (I : Type) [Fintype I] [DecidableEq I] (M : Finset ℂ) :
    ∃ E : Finset ℂ,∀ (k : Type) [Field k] (v : Descent.Place k),
      v.Avoids E → Accept D I M v := by
  let Z := (I → D → D) × Data M I D
  let F : Z → Data ℂ I D := fun z t => z.2 t
  have each (z : Z) : ∃ E : Finset ℂ, ∀ (k : Type) [Field k] (v : Descent.Place k),
      v.Avoids E → ∀ (x y : Data v.A I D), v.A.subtype ∘ x = F z →
      v.A.subtype ∘ y = adj (F z) → Anchor z.1 (F z) (adj (F z)) →
      Anchor z.1 (v.reduce ∘ x) (v.reduce ∘ y) := by
    by_cases h : Anchor z.1 (F z) (adj (F z))
    · obtain ⟨E,hE⟩ := h.protect
      exact ⟨E,fun k _ v hp x y ex ey _ => hE k v hp x y ex ey⟩
    exact ⟨∅,fun _ _ _ _ _ _ _ _ h' => (h h').elim⟩
  choose E hE using each
  refine ⟨univ.biUnion E,fun k _ v hp p x y hx hy he => ?_⟩
  let z : Z := ⟨p,fun t => ⟨_,hx t⟩⟩
  exact hE z k v (fun a ha => hp a (mem_biUnion.mpr ⟨z,mem_univ _,ha⟩))
    x y rfl hy (by rw [hy] at he; exact he)

theorem accept_all (b : ℕ) (M : Finset ℂ) :
    ∃ E : Finset ℂ,∀ (k : Type) [Field k] (v : Descent.Place k),v.Avoids E →
      ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I ≤ b → Accept D I M v := by
  choose E hE using fun i : Fin (b+1) => accept_one D (Fin i.val) M
  refine ⟨univ.biUnion E,fun k _ v hp I _ _ hi p x y hx hy he => ?_⟩
  let i : Fin (b+1) := ⟨Fintype.card I,Nat.lt_succ_of_le hi⟩
  let e : Fin i.val ≃ I := (Fintype.equivFin I).symm
  have H := hE i k v (fun a ha => hp a (mem_biUnion.mpr ⟨i,mem_univ _,ha⟩))
    (p ∘ e) (retag e x) (retag e y) (fun _ => hx _) (congrArg (retag e) hy) (he.retagged e)
  change Anchor (p ∘ e) (retag e (v.reduce ∘ x)) (retag e (v.reduce ∘ y)) at H
  have h := H.retagged e.symm
  rw [retag_back,retag_back,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] at h
  exact h

end Holant.Channel.Filtration.Local
