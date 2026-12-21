import Framework.FiniteFamily
import Framework.Moment

/-! Ordinary diagrams at one boundary. The same finite menu spans the entire layer of synchronized powers for every specialization of the alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Uniform
open Interpolation

variable {D B : Type} [Fintype D] [DecidableEq D] (F : Alphabet D)

def output (G : Diagram F B) (x : Frames.Point F) := G.graph.eval (Frames.refill F x)

def entries : Frames.Point F := fun i => F.entry i.1 i.2

theorem original (G : Diagram F B) : output F G (entries F)=G.eval := by
  have h : Frames.refill F (entries F)=F.table := by funext i;cases i <;> rfl
  rw [output,h];rfl

theorem regular (n : ℕ) (G : Diagram F B) (j : Fin n → B → D) :
    Regular (fun x => power n (output F G x) j) :=
  Regular.prod fun b => Frames.coordinates F G (j b)

theorem menu (B : Type) [Fintype B] (n : ℕ) :
    ∃ s : Finset (Diagram F B), ∀ G : Diagram F B, ∃ c : s → MvPolynomial (Frames.Coord F) ℂ,
      ∀ x, power n (output F G x)=∑ i, MvPolynomial.eval x (c i) • power n (output F i.val x) := by
  classical
  exact vectors (v := fun G x => power n (output F G x)) (regular F n)

theorem layer_eq (B : Type) [Fintype B] (n : ℕ) :
    ∃ s : Finset (Diagram F B), ∀ x,
      layer (Set.range (fun G : Diagram F B => output F G x)) n=
      layer (Set.range (fun i : s => output F i.val x)) n := by
  obtain ⟨s,h⟩ := menu F B n
  refine ⟨s,fun x => le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)⟩
  · rintro _ ⟨_,⟨G,rfl⟩,rfl⟩
    obtain ⟨c,k⟩ := h G
    rw [k x]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_,⟨i,rfl⟩,rfl⟩)
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  exact ⟨_,⟨i.val,rfl⟩,rfl⟩

theorem identities (B : Type) [Fintype B] (n : ℕ) :
    ∃ s : Finset (Diagram F B), ∀ x (L : Module.Dual ℂ ((Fin n → B → D) → ℂ)),
      (∀ G : Diagram F B, L (power n (output F G x))=0) ↔
      ∀ G ∈ s, L (power n (output F G x))=0 := by
  obtain ⟨s,h⟩ := menu F B n
  refine ⟨s,fun x L => ⟨fun t G _ => t G,fun t G => ?_⟩⟩
  obtain ⟨c,k⟩ := h G
  rw [k x,map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul,t _ i.property,smul_zero]

end Holant.Framework.Uniform
