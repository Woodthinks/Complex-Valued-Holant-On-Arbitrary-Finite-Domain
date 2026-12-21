import Framework.UniformDiagrams

/-! Equations with parameter-dependent coefficients. Failure is relatively open on every parameter subset. The finite list here is existential. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Uniform
open Interpolation

variable {D B I J : Type} [Fintype D] [DecidableEq D] (F : Alphabet D)

def checkAt (z : (I → ℂ) → Frames.Point F) (P : J → (I ⊕ (B → D) → ℂ) → ℂ)
    (x : I → ℂ) (G : Diagram F B) (j : J) := P j (Sum.elim x (output F G (z x)))

variable {F}
variable {z : (I → ℂ) → Frames.Point F} {P : J → (I ⊕ (B → D) → ℂ) → ℂ}
variable (hz : ∀ i, Regular fun x => z x i) (hP : ∀ j, Regular (P j))
include hz hP

theorem check_regular (G : Diagram F B) (j : J) :
    Regular (fun x => checkAt F z P x G j) := by
  refine (hP j).comp (g := fun x => Sum.elim x (output F G (z x))) ?_
  rintro (i|y)
  · exact Regular.var i
  exact (Frames.coordinates F G y).comp hz

theorem uniform [Fintype I] :
    ∃ s : Finset (Diagram F B), ∀ x,
    (∀ G j, checkAt F z P x G j=0) ↔ ∀ G ∈ s, ∀ j, checkAt F z P x G j=0 := by
  classical
  obtain ⟨s,h⟩ := family (p := fun i : Diagram F B × J => fun x =>
    checkAt F z P x i.1 i.2) (fun i => check_regular hz hP _ _)
  refine ⟨s.image Prod.fst,fun x => ⟨fun k G _ => k G,fun k G j => ?_⟩⟩
  exact (h x).mpr (fun i m => k _ (Finset.mem_image_of_mem _ m) _) (G,j)

theorem relatively_open (A : Set (I → ℂ)) :
    IsOpen {x : A | ∃ G j, checkAt F z P x.val G j≠0} := by
  have h := open_failure (p := fun i : Diagram F B × J => fun x =>
    checkAt F z P x i.1 i.2) (fun i => check_regular hz hP _ _)
  simp only [Prod.exists] at h
  exact h.preimage continuous_subtype_val

theorem counterexamples [Fintype I] :
    ∃ s : Finset (Diagram F B), ∀ x, (∃ G j, checkAt F z P x G j≠0) ↔
      ∃ G ∈ s, ∃ j, checkAt F z P x G j≠0 := by
  obtain ⟨s,h⟩ := uniform hz hP
  refine ⟨s,fun x => ?_⟩
  simpa only [not_forall,exists_prop] using not_congr (h x)

end Holant.Framework.Uniform
