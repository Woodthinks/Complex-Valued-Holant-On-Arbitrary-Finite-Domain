import Holant.ManyBypass
import Holant.CoverSeparation
import Holant.ManyFourPort

/-! Closing the four ends of a packed block by two sheet permutations gives
a closed diagram on the same packed source. Removing identity sheets then
expresses every such cover value as a scalar times a whole-graph cover value. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Many
open Cook.Directed

variable {C D W : Type} {B E : Bundle C}

/-- Read a gate with two slots as a four-port tensor, keeping each incoming
slot paired with its outgoing slot. -/
def orderedFour (e : (Σ c, B.port c) ≃ Bool) (M : Gate B D) : Four D :=
  fun x => M (fun c p => x (e ⟨c,p⟩,false)) (fun c p => x (e ⟨c,p⟩,true))

private def coverNet (e : (Σ c, B.port c) ≃ Bool) (a : Cover) : Net B Unit where
  n := a.n
  label _ := ()
  wire c :=
    { toFun := fun p => (a.perm (e ⟨c,p.2⟩) p.1, p.2)
      invFun := fun p => ((a.perm (e ⟨c,p.2⟩)).symm p.1, p.2)
      left_inv := by rintro ⟨i,p⟩; simp
      right_inv := by rintro ⟨i,p⟩; simp }

private def coverStates (e : (Σ c, B.port c) ≃ Bool) (a : Cover) :
    (Fin a.n → Bool → D) ≃ (Fin a.n → State B D) where
  toFun z i c p := z i (e ⟨c,p⟩)
  invFun z i b := z i (e.symm b).1 (e.symm b).2
  left_inv := by intro x; funext i b; simp
  right_inv := by
    intro x
    funext i c p
    exact congrArg (fun q : Σ c, B.port c => x i q.1 q.2) (e.symm_apply_apply ⟨c,p⟩)

variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
private theorem coverNet_value (e : (Σ c, B.port c) ≃ Bool) (a : Cover) (M : Gate B D) :
    (coverNet e a).value (fun _ => M) = a.value (orderedFour e M) := by
  rw [Cover.value_eq_sum, Net.value, Wiring.coverSum]
  refine Fintype.sum_equiv (coverStates e a).symm _ _ ?_
  intro x
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold orderedFour
  congr 1
  · funext c p
    exact (congrArg (fun q : Σ c, B.port c => x i q.1 q.2) (e.symm_apply_apply ⟨c,p⟩)).symm
  · funext c p
    exact (congrArg (fun q : Σ c, B.port c => x (a.perm (e ⟨c,p⟩) i) q.1 q.2)
      (e.symm_apply_apply ⟨c,p⟩)).symm

variable [Fintype W]

/-- A two-loop cover of an ordinary four-port block reads a whole-graph
cover, even when parts of the block were made from identity sheets. -/
theorem block_cover_value (J : Block (root C) B E W Bool)
    (e : (Σ c, B.port c) ≃ Bool) (a : Cover) :
    ∃ (b : Sheets C) (k : ℕ), ∀ T : Op C D,
      a.value (orderedFour e (J.value (padded T))) = (Fintype.card D : ℂ)^k * b.value T := by
  let N : Net (root C) Bool := (coverNet e a).substitute (fun _ => J)
  refine ⟨Bypass.removed N, Bypass.circles N, fun T => ?_⟩
  rw [← coverNet_value, ← Net.value_substitute (K := fun _ => J)]
  exact Bypass.remove_value N T

/-- Passing of an ordinary four-port block is constant on the entire
closure of the independent edge gauges of the packed source. -/
theorem block_four_passes_orbit {T U : Op C D} (hu : U ∈ closure (orbit T))
    (J : Block (root C) B E W Bool) (e : (Σ c, B.port c) ≃ Bool) :
    Directed.PassesBase (orderedFour e (J.value (padded U))) ↔
      Directed.PassesBase (orderedFour e (J.value (padded T))) := by
  apply Invariant.passes_of_values
  intro a
  obtain ⟨b,k,h⟩ := block_cover_value (D := D) J e a
  rw [h U,h T,closure_value hu b]

section Alphabet

variable {F : Alphabet D} {G : Instance F} {A : Bundle (Color G)}

/-- Every ordinary four-port diagram with paired slots from a balanced
whole-graph representative passes whenever the original alphabet passes. -/
theorem shape_orderedFour_passes {U : Op (Color G) D}
    (hF : Directed.Passes F) (hu : U ∈ closure (orbit (network G)))
    {M : Gate A D} (hm : Shape (start U) A M) (e : (Σ c, A.port c) ≃ Bool) :
    Directed.PassesBase (orderedFour e M) := by
  obtain ⟨Z,hZ,R,K,hK,rfl⟩ := hm
  choose tags htags using hK
  let J : Block (root (Color G)) A R Z Bool := ⟨tags,K.entry,K.exit⟩
  have he : J.value (padded U) = K.value id := by
    ext x y
    simp only [Block.value, Matrix.of_apply,J,htags,id_eq]
  rw [← he,block_four_passes_orbit hu J e]
  let L : Block (root (Color G)) A R Z (Gate (root (Color G)) D) :=
    ⟨padded (network G) ∘ tags,K.entry,K.exit⟩
  have hl : Shape (start (network G)) A (J.value (padded (network G))) :=
    ⟨Z,hZ,R,L,fun w => ⟨tags w,rfl⟩,rfl⟩
  obtain ⟨H,hH⟩ := shape_four_port G (e.prodCongr (Equiv.refl Bool)) hl
  change H.eval = orderedFour e (J.value (padded (network G))) at hH
  exact hH ▸ hF H

end Alphabet

end Holant.Many
