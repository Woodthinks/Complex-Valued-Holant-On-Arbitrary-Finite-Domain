import Holant.ClassicalImage

/-!
# Simultaneous slice coordinates at a finest register

For one position and a disjoint set of its neighbors, the normalized
joint marginal gives a single space of weighted matrix units for each
parent label. The description is uniform over all other local labels.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Center

open Conditional MatchedSpace Change Assembly

variable {I : Type} [Fintype I] [DecidableEq I] {B J : I → Type}
  [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] [∀ i, Fintype (J i)]
  [∀ i, DecidableEq (B i)]
  {E : ∀ i, J i → Op (B i)} {f : Config B → ℂ} {s : Finset I} {t : I}
  {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} {P : ∀ i, Placement C D (B i)}
  {W : ∀ i, Op (B i)}

def cuts (E : ∀ i, J i → Op (B i)) (f : Config B → ℂ) (ht : t ∉ s) (a : Config J) :=
  reduced (project E f a) ((Change.Bundle.view B s).add t ht)

structure LocalCut (P : ∀ i, Placement C D (B i)) (S : Set (Gate G D))
    (E : ∀ i, J i → Op (B i)) (f : Config B → ℂ) (ht : t ∉ s) where
  M : Blocks (B t) (Config B × Change.Slice B s)
  c : ℂ
  live : c ≠ 0
  rho : M.rho = c • retain (family E) (cuts E f ht)
  e : Fin M.n ≃ J t
  parent : ∀ j, E t (e j) = block M j
  gate : ((P t).pair ((arena P).pair (space P s))).Allows S M.rho
  phase : ∀ a, project E f a ≠ 0 → slices (cuts E f ht a) = sector M (e.symm (a t))

theorem simultaneous (H : Physical S) (hf : Available P S f)
    (h : ∀ i, Finest S (P i) (W i) (E i))
    (hs : ∀ i, SupportOf (reduced f (Change.Bundle.one B i)) (W i))
    (hne : W t ≠ 0) (ht : t ∉ s) :
    Nonempty (LocalCut P S E f ht) := by
  have he (j : I) := (h j).1.sectors
  have hc := project_cover he (f := f) (fun j => (h j).1.total.symm ▸ hs j) t
  rw [(h t).1.total] at hc
  have hl (a : Config J) : Channel.left (cuts E f ht a) =
      reduced (project E f a) (Change.Bundle.one B t) := Change.first _ _
  have hm : Covers (W t) (fun a => Channel.left (cuts E f ht a)) := by
    simp only [hl]
    exact hc
  have hk (a : Config J) : E t (a t) * Channel.left (cuts E f ht a) =
      Channel.left (cuts E f ht a) := by
    rw [hl,project_inside he]
  let L : Layout P ((Change.Bundle.view B s).add t ht) ((P t).pair (space P s)) :=
    (single P t).pair (view P s) (by simpa using ht) (by simp)
  have hv := (projected H he (fun j => (h j).1.gate) hf).marginal L
  have hp (a : Config J) : (cuts E f ht a).PosSemidef := reduced_psd _ _
  obtain ⟨M,c,hn,hr,e,hb⟩ := joint (parent := fun a : Config J => a t)
    H (family_sectors he) (h t) hp hk hv hm hne
  refine ⟨M,c,hn,hr,e,hb,?_,fun a ha => ?_⟩
  · rw [hr]
    exact OpenCone.smul ((order _ _ _).move hv) c
  apply common_space (family_sectors he) hn hr a (e.symm (a t)) (hp a)
  · rw [← hb,Equiv.apply_symm_apply,hk]
  rw [hl]
  exact nonzero_marginal _ ha

end Center

end Holant.Pauli

