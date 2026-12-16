import Holant.ShapePorts
import Holant.RankFields

/-! A path from the ordinary diagrams to an algebraic source, including
diagrams without labelled vertices. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Bundle Rank Holant.Interpolation
variable {C D : Type} {A B H E : Bundle C}
variable [Fintype C] [DecidableEq C] [Fintype D]
variable {S : Set (Gate A D)} {M : Gate B D}

theorem one_shape {G : Gate A D} (h : G ∈ S) : Shape S A G := by
  let f := fun c => (Equiv.uniqueProd (A.port c) Unit).trans (Equiv.emptySum Empty _).symm
  let J : Block A A (void C) Unit (Gate A D) := ⟨fun _ => G,f,f⟩
  refine ⟨Unit,inferInstance,_,J,fun _ => h,?_⟩
  let : Unique (State (void C) D) :=
    ⟨⟨fun _ p => nomatch p⟩,fun _ => by funext c p; nomatch p⟩
  ext x y
  rw [Block.value,Matrix.of_apply,Fintype.sum_unique,Fintype.prod_unique]
  rfl

theorem Shape.common (h : Common S) (B : Bundle C) : Common {M | Shape S B M} := by
  obtain ⟨K,hK,h⟩ := h
  refine ⟨K,hK,?_⟩
  rintro _ ⟨W,hW,E,J,hJ,rfl⟩ x y
  rw [Block.value,Matrix.of_apply]
  exact K.sum_mem fun _ _ => K.prod_mem fun w _ => h _ (hJ w) _ _

def OpenCone (S : Set (Gate A D)) (B : Bundle C) (M : Gate B D) :=
  tab M ∈ cone (tab '' {U | Shape S B U})

theorem Shape.openCone (h : Shape S B M) : OpenCone S B M :=
  subset_cone _ ⟨M,h,rfl⟩

theorem OpenCone.smul (h : OpenCone S B M) (a : ℂ) : OpenCone S B (a • M) :=
  cone_smul h a

theorem OpenCone.of_scaled {a : ℂ} (h : Shape S B (a • M)) (ha : a ≠ 0) : OpenCone S B M := by
  simpa only [inv_smul_smul₀ ha] using h.openCone.smul a⁻¹

theorem OpenCone.saturated (h : tab M ∈ cone (tab '' {U | OpenCone S B U})) :
    OpenCone S B M := by
  apply cone_mono _ h
  rintro _ ⟨_,hu,rfl⟩
  exact hu

end Holant.Cook.Directed
