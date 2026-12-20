import Holant.ClassicalSectorTuple
import Holant.ClassicalRelations

/-! The tuple zero constraint and the selected physical line value
combine in the same residue family. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Display.SectorTuple
open ClassicalSum
open scoped Classical
attribute [local instance] tupleSort

variable {K : Type} [Fintype K] [DecidableEq K]
  {L : K → Type} [∀ k,Fintype (L k)] (default : ∀ k,L k)
  {σ I A F : Type} {D : σ → Type} [∀ t,Fintype (D t)] [Fintype I]
  [CommRing A] [Field F] {s : I → σ} (C : Family D)
  (φ : A →+* ℂ) (ρ : A →+* F)
  (tag : Tuple D s → K) (row : Tuple D s → ∀ k,L k) (weight : ∀ k,L k → F)

omit [Fintype K] [DecidableEq K] [∀ k,Fintype (L k)] in
theorem value_residue
    (constraint : C.residue φ ρ s (fun x => if valid default (tag x) (row x) then 1 else 0))
    (line : C.residue φ ρ s (fun x => weight (tag x) (row x (tag x)))) :
    C.residue φ ρ s (fun x => value default (tag x) (weight (tag x)) (row x)) := by
  obtain ⟨a,ha,ea⟩ := constraint
  obtain ⟨b,hb,eb⟩ := line
  refine ⟨fun x => a x * b x,(C.integral φ).mul ha hb,?_⟩
  funext x
  have ca := congrFun ea x
  have cb := congrFun eb x
  simp only [Function.comp_apply] at ca cb ⊢
  rw [map_mul,← ca,← cb]
  by_cases good : valid default (tag x) (row x) <;> simp [value,good]

end Holant.Pauli.Display.SectorTuple
