import Holant.PlacementHard
import Holant.CookReference

/-! The isolated block branch returns to the same Gram theorem. The
sector evaluator needs just the selected Hermitian transfer and its
identity. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Cook.TwoWire
open Holant.Cook.Directed Rank Oracle Channel Matrix

abbrev singlePort : Bundle Unit where
  port _ := Unit

variable {X Y : Type}

def singlePlace (X : Type) : Placement Unit X X where
  bundle := singlePort
  sign _ _ := false
  basis := ⟨fun x => x () (),fun i _ _ => i,by intro x; funext c p; cases c; cases p; rfl,
    fun _ => rfl⟩

def pairRelabel : Bundle.Match pairPorts (singlePort.join singlePort) :=
  fun _ => {
    toFun := fun b => if b then .inr () else .inl ()
    invFun := Sum.elim (fun _ => false) (fun _ => true)
    left_inv := by rintro (_|_) <;> rfl
    right_inv := by rintro (x|x) <;> cases x <;> rfl }

theorem label_value (V : Gate X) :
    Bundle.relabel pairRelabel pairRelabel (paired V) =
      ((singlePlace X).pair (singlePlace X)).encode V := rfl

variable [Fintype X] [DecidableEq X] [Nonempty X] {code answer : Y → Word} {V : Gate X}

theorem isolated_gram (legal : ∃ a, Matches code answer a) (ha : Alg V)
    (h : GramObstruction V)
    (s : FiniteSupply true (Matches code answer) (Set.range fun b => paired (withId V b))) :
    Hard code answer := by
  let S := Set.range fun b => paired (withId V b)
  have ho : 1 ∈ S := ⟨false,paired_one⟩
  have hv : paired V ∈ S := ⟨true,rfl⟩
  have adj : ∀ M ∈ S, OpenCone S pairPorts Mᴴ := by
    rintro _ ⟨_|_,rfl⟩
    · change OpenCone S pairPorts (paired (1 : Gate X))ᴴ
      rw [paired_one,Matrix.conjTranspose_one]
      exact (one_shape ho).openCone
    · change OpenCone S pairPorts (paired Vᴴ)
      rw [h.1.eq]
      exact (one_shape hv).openCone
  have hc : Common S := by
    have a : Common ({1} : Set (Directed.Gate pairPorts X)) := by
      refine ⟨⊥,inferInstance,?_⟩
      rintro M rfl'
      rw [Set.mem_singleton_iff.mp rfl']
      exact within_one _
    apply (a.insert (U := paired V) (fun _ _ => ha _ _)).mono
    rintro _ ⟨_|_,rfl⟩
    · exact Or.inr paired_one
    · exact Or.inl rfl
  apply (singlePlace X).gram legal s ho (fun _ => ⟨false⟩) hc adj h
  rw [Placement.Allows,← label_value]
  exact ((one_shape hv).relabel _ _).openCone

end Holant.Cook.TwoWire
