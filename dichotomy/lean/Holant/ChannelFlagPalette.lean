import Holant.ChannelFlagAt

/-!
# A common residue bound for all bounded arrays over a finite palette

The bound includes every partition of every coordinate alphabet.
Consequently a local chart may permute the ports and the labels on
each port without enlarging the set of exceptional primes.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Holant.Channel.Filtration.Local
open Finset
open scoped Classical

variable (D : Type) [Fintype D] [DecidableEq D]

def Accept (I : Type) [Fintype I] [DecidableEq I] (M : Finset ℂ)
    {k : Type} [Field k] (v : Descent.Place k) : Prop :=
  ∀ (p : I → D → D) (x y : Data v.A I D),
    (∀ t,(x t : ℂ) ∈ M) → v.A.subtype ∘ y = adj (v.A.subtype ∘ x) →
    Anchor p (v.A.subtype ∘ x) (v.A.subtype ∘ y) →
      Anchor p (v.reduce ∘ x) (v.reduce ∘ y)

def Approved (I : Type) [Fintype I] [DecidableEq I] (M : Finset ℂ)
    (N : ℕ) : Prop :=
  ∀ (k : Type) [Field k] (v : Descent.Place k), N < ringChar k → Accept D I M v

theorem approve_one (I : Type) [Fintype I] [DecidableEq I] {M : Finset ℂ}
    (halg : ∀ z ∈ M, IsAlgebraic ℚ z) :
    ∃ N, Approved D I M N := by
  let Z := (I → D → D) × Data M I D
  let F : Z → Data ℂ I D := fun z t => z.2 t
  have each (z : Z) : ∃ N : ℕ, ∀ (k : Type) [Field k] (v : Descent.Place k),
      N < ringChar k → ∀ (x y : Data v.A I D), v.A.subtype ∘ x = F z →
      v.A.subtype ∘ y = adj (F z) → Anchor z.1 (F z) (adj (F z)) →
      Anchor z.1 (v.reduce ∘ x) (v.reduce ∘ y) := by
    by_cases h : Anchor z.1 (F z) (adj (F z))
    · have hf (t) : IsAlgebraic ℚ (F z t) := halg _ (z.2 t).property
      have hd (t) : IsAlgebraic ℚ (adj (F z) t) :=
        IsAlgebraic.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom (hf t)
      obtain ⟨N,hN⟩ := h.large_at hf hd
      exact ⟨N,fun k _ v hp x y ex ey _ => hN k v hp x y ex ey⟩
    exact ⟨0,fun _ _ _ _ _ _ _ _ h' => (h h').elim⟩
  choose N hN using each
  refine ⟨∑ z, N z,fun k _ v hp p x y hx hy he => ?_⟩
  let z : Z := ⟨p,fun t => ⟨_,hx t⟩⟩
  exact hN z k v ((single_le_sum (f := N) (fun _ _ => Nat.zero_le _)
    (mem_univ _)).trans_lt hp) x y rfl hy (by rw [hy] at he; exact he)

theorem approve_all (b : ℕ) {M : Finset ℂ} (halg : ∀ z ∈ M, IsAlgebraic ℚ z) :
    ∃ N : ℕ, ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I ≤ b →
      Approved D I M N := by
  choose N hN using fun i : Fin (b+1) => approve_one D (Fin i.val) halg
  refine ⟨∑ i, N i,fun I _ _ hi k _ v hp p x y hx hy he => ?_⟩
  let i : Fin (b+1) := ⟨Fintype.card I, Nat.lt_succ_of_le hi⟩
  let e : Fin i.val ≃ I := (Fintype.equivFin I).symm
  have H := hN i k v ((single_le_sum (f := N) (fun _ _ => Nat.zero_le _)
    (mem_univ _)).trans_lt hp) (p ∘ e) (retag e x) (retag e y)
    (fun _ => hx _) (congrArg (retag e) hy) (he.retagged e)
  change Anchor (p ∘ e) (retag e (v.reduce ∘ x)) (retag e (v.reduce ∘ y)) at H
  have h := H.retagged e.symm
  rw [retag_back,retag_back,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] at h
  exact h

end Holant.Channel.Filtration.Local
