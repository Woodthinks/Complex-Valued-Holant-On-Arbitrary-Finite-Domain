import Framework.Truncation
import Framework.MatrixSection

/-! In equality coordinates the least even binary lifts are order-isomorphic to transpose-closed projective monoids with zero and identity. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Systems
open Paths Matrix

variable {D : Type} [Fintype D] [DecidableEq D] {C E : System D}

theorem two (p : EvenOnly C) :
    through 2 C ≤ through 2 E ↔ project C ≤ project E := by
  constructor
  · intro h M m
    exact (h Bool _ (show toTable M ∈ through 2 C Bool from ⟨by simp,m⟩)).2
  intro t A _ f k
  obtain ⟨n,u⟩ := k
  refine ⟨n,?_⟩
  have q : Fintype.card A=0 ∨ Fintype.card A=1 ∨ Fintype.card A=2 := by omega
  rcases q with z|o|b
  · let _ := Fintype.card_eq_zero_iff.mp z
    exact level_zero E A f
  · rw [p A (by rw [o];exact ⟨0,rfl⟩) f u]
    exact E.property.zero _
  let e := Fintype.equivOfCardEq (show Fintype.card A=Fintype.card Bool by simpa using b)
  let g : Table D Bool := fun x => f (x ∘ e)
  let M := Matrix.of fun i j => g (fun a : Bool => if a then j else i)
  have a : toTable M=g := table_eq g
  have h : M ∈ (project C).val :=
    show toTable M ∈ C.val Bool from a.symm ▸ C.property.rename e u
  have w : toTable M ∈ E.val Bool := t h
  rw [a] at w
  simpa only [g,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
    using E.property.rename e.symm w

theorem at_two (C : System D) : project (P 2 C)=project C := by
  apply Subtype.ext
  ext M
  constructor
  · exact fun k => below 2 C Bool _ k
  exact fun m => subset (through _ C) _ _ ⟨by simp,m⟩

theorem even_of_le (p : C ≤ E) (q : EvenOnly E) : EvenOnly C :=
  fun A _ w f m => q A w f (p A _ m)

abbrev Binary (D : Type) [Fintype D] [DecidableEq D] :=
  {C : System D // EvenOnly C ∧ P 2 C=C}

def binaryIso (D : Type) [Fintype D] [DecidableEq D] :
    Binary D ≃o Projective D where
  toFun x := project x.val
  invFun y := ⟨P 2 (lift y),even_of_le (below _ _) (lift_even _),earlier le_rfl _⟩
  left_inv := by
    intro z
    apply Subtype.ext
    refine determined (earlier le_rfl _) z.property.2 ?_
    rw [recover]
    exact le_antisymm ((two (lift_even _)).mpr (image _).le)
      ((two z.property.1).mpr (image _).ge)
  right_inv y := (at_two _).trans (image y)
  map_rel_iff' := by
    intro x y
    change project x.val ≤ project y.val ↔ x.val ≤ y.val
    rw [← two x.property.1,← section_le,x.property.2]

end Holant.Framework.Systems
