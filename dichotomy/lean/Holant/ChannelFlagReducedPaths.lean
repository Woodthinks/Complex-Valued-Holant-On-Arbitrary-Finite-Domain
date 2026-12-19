import Holant.ChannelFlagIntegralPaths

/-!
# No increase in the number of projective paths

Keep one nonempty fibre of representatives for each of the old
projective classes. The minor test identifies all walks in the same
fibre after reduction, even if new coincidences occur.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Channel.Filtration.Link
open Matrix Finset
open scoped Classical
variable {O L K J : Type} [CommRing O] [Field L] [Field K]
    {φ : O →+* L} {ρ : O →+* K}
    {X : J → Type} [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]
    {E : Edges L X} {G : Edges K X}

def Lifts (φ : O →+* L) (ρ : O →+* K) (E : Edges L X) (G : Edges K X) :=
  ∀ i j B,G i j B → ∃ A,E i j A ∧ Specializes φ ρ A B

namespace Lifts
variable (h : Lifts φ ρ E G)
include h

theorem walk {i j : J} {B : Map K (X i) (X j)} (e : Walk G i j B) :
    ∃ A, Walk E i j A ∧ Specializes φ ρ A B := by
  induction e with
  | one i => exact ⟨_,.one i,.refl⟩
  | step i j B e =>
    obtain ⟨A,hA,ha⟩ := h i j B e
    exact ⟨A,.step _ _ _ hA,ha⟩
  | reverse _ ih =>
    obtain ⟨A,hA,ha⟩ := ih
    exact ⟨_,.reverse hA,ha.inv⟩
  | product _ _ iu iv =>
    obtain ⟨A,hA,ha⟩ := iu
    obtain ⟨B,hB,hb⟩ := iv
    exact ⟨_,.product hA hB,hb.comp ha⟩

theorem limited {n : ℕ} (hφ : Function.Injective φ) (hn : (paths E).Limited n) :
    (paths G).Limited n := by
  intro i j
  obtain ⟨s,hs,hu⟩ := hn i j
  let fibre (A : Map L (X i) (X j)) (B : Map K (X i) (X j)) :=
    ∃ R, Specializes φ ρ R B ∧ ∃ c : L, R.val = c • A.val
  let t := s.filter fun a => ∃ b, fibre a b
  have ht (a : ↥t) : ∃ b, fibre a b := (mem_filter.mp a.property).2
  choose rep hr using ht
  refine ⟨t.attach.image rep,card_image_le.trans ?_,?_⟩
  · rw [card_attach]
    exact (card_filter_le _ _).trans hs
  intro B hB
  obtain ⟨A,hA,ha⟩ := h.walk hB
  obtain ⟨Q,hQ,c,hq⟩ := hu A hA
  let y : ↥t := ⟨Q,mem_filter.mpr ⟨hQ,B,A,ha,c,hq⟩⟩
  obtain ⟨R,hr',d,hd⟩ := hr y
  exact ⟨rep y,mem_image_of_mem _ (mem_attach _ y),ha.proportional hφ hr' hq hd⟩

end Lifts

variable {D : Links L X} {P : Links K X}
    {Seed Goal : J → Prop}

structure Retains (φ : O →+* L) (ρ : O →+* K)
    (D : Links L X) (Seed : J → Prop) (P : Links K X) (Goal : J → Prop) : Prop where
  up : ∀ i j a b B,P i j a b B → ∃ A,D i j a b A ∧ Specializes φ ρ A B
  down : ∀ i j a b A,D i j a b A → ∃ B,P i j a b B
  seeds : ∀ i, Seed i → Goal i

namespace Retains
variable (h : Retains φ ρ D Seed P Goal)
include h

theorem tether {i : J} (e : Tether D Seed i) : Tether P Goal i := by
  induction e with
  | base s => exact .base (h.seeds _ s)
  | arrive e _ ih =>
    obtain ⟨_,hB⟩ := h.down _ _ _ _ _ e
    exact .arrive hB ih
  | depart e _ ih =>
    obtain ⟨_,hB⟩ := h.down _ _ _ _ _ e
    exact .depart hB ih

theorem unbound_lifts : Lifts φ ρ (unbound D Seed) (unbound P Goal) := by
  rintro i j B ⟨hb,a,b,hp⟩
  obtain ⟨A,ha,hB⟩ := h.up i j a b B hp
  exact ⟨A,⟨fun t => hb (h.tether t),a,b,ha⟩,hB⟩

theorem oriented {s : J → Bool} (he : Oriented D Seed s) : Oriented P Goal s := by
  intro i j a b B hb hq
  obtain ⟨A,ha,_⟩ := h.up i j a b B hb
  exact he i j a b A ha (fun t => hq (h.tether t))

end Retains
end Holant.Channel.Filtration.Link
