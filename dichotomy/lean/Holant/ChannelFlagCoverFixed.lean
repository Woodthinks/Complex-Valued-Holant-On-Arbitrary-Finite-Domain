import Holant.ChannelFlagCoverLayer

/-!
# Descent of a unitriangular correction

Averaging layer by layer terminates because only finitely many
weight differences occur. The invariant correction is one matrix
on each original edge, assigned to every sheet.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Packed

open Module Finset
open scoped Classical

variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

namespace Cover

variable {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ]


def spread (Γ : Type) (a : Physical.Group K C D) : Board K Γ C D := fun x => a x.2

variable {w : C → D → ℝ} {S : Set (Board K Γ C D)} {p : ℕ} [CharP K p]

omit [DecidableEq Γ] [Fintype C] [DecidableEq C] in
theorem Family.settle (h : Family w S) (hp : (Fintype.card Γ).Coprime p)
    (s : Finset ℝ) (a : Board K Γ C D) (ha : a ∈ S)
    (prior : ∀ γ x, gap w x ∉ s → entry (shift γ a) x = entry a x)
    (order : ∀ x : Addr Γ C D, gap w x ∉ s → ∀ t ∈ s, gap w x ≤ t) :
    ∃ b ∈ S, ∀ γ x, entry (shift γ b) x = entry b x := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hn
    · exact ⟨a,ha,fun γ x => prior γ x (notMem_empty _)⟩
    obtain ⟨δ,hδ,le⟩ := s.exists_min_image id hn
    obtain ⟨b,hb,hb'⟩ := h.layer ha (δ := δ)
      (fun γ x hx => prior γ x (fun e => hx.not_ge (le _ e))) hp
    have processed (x : Addr Γ C D) (hx : gap w x ∉ s.erase δ) : gap w x ≤ δ := by
      by_cases hx' : gap w x ∈ s
      · exact (not_not.mp fun e => hx (mem_erase.mpr ⟨e,hx'⟩)).le
      exact order _ hx' _ hδ
    exact ih (s.erase δ) (erase_ssubset hδ) b hb
      (fun γ x hx => hb' γ x (processed x hx))
      (fun x hx t ht => (processed x hx).trans (le t (mem_of_mem_erase ht)))

omit [DecidableEq Γ] [DecidableEq C] in
theorem Family.constant (h : Family w S) (hp : (Fintype.card Γ).Coprime p) (hn : S.Nonempty) :
    ∃ b : Physical.Group K C D, spread Γ b ∈ S := by
  obtain ⟨a,ha⟩ := hn
  let s := (univ : Finset (Addr Γ C D)).image (gap w)
  have full (x : Addr Γ C D) : gap w x ∈ s := mem_image_of_mem _ (mem_univ x)
  obtain ⟨b,hb,he⟩ := h.settle hp s a ha
    (fun _ x hx => False.elim (hx (full x))) (fun x hx => False.elim (hx (full x)))
  let q := fun c => b (1,c)
  have e : spread Γ q = b := by
    funext x
    apply Units.ext
    ext i j
    have t := he x.1 ((1,x.2),i,j)
    simp only [entry,shift,one_mul,Prod.mk.eta] at t
    exact t.symm
  exact ⟨q,e.symm ▸ hb⟩


end Cover

end Packed

end Holant.Channel.Filtration