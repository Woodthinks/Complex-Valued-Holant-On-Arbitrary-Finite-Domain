import Holant.ShapeCone

/-! Parallel placement of an arbitrary finite list of tensors, including
the empty list. The list may contain different matrices on each site. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Bundle Holant.Interpolation
variable {C D W Z : Type} {A B H : Bundle C}
variable [Fintype C] [DecidableEq C] [Fintype D]
variable {S : Set (Gate A D)}

namespace Bundle

def bank (B : Bundle C) (W : Type) [Fintype W] : Bundle C where
  port c := W × B.port c
  dec _ := Classical.typeDecidableEq _

def select [Fintype W] (x : State (bank B W) D) (w : W) : State B D :=
  fun c p => x c (w,p)

def parallel [Fintype W] (T : W → Gate B D) : Gate (bank B W) D :=
  Matrix.of fun x y => ∏ w, T w (select x w) (select y w)

def addPort (X W : Type) : X ⊕ W × X ≃ Option W × X where
  toFun
    | .inl i => (none,i)
    | .inr (w,i) => (some w,i)
  invFun
    | (none,i) => .inl i
    | (some w,i) => .inr (w,i)
  left_inv := by rintro (_|⟨_,_⟩) <;> rfl
  right_inv := by rintro ⟨_|_,_⟩ <;> rfl

omit [Fintype C] [DecidableEq C] [Fintype D] in
theorem parallel_equiv [Fintype W] [Fintype Z] (e : W ≃ Z) (T : Z → Gate B D) :
    let f : Match (bank B W) (bank B Z) := fun _ => e.prodCongr (Equiv.refl _)
    relabel f f (parallel (T ∘ e)) = parallel T := by
  ext x y
  exact e.prod_comp (fun z => T z (select x z) (select y z))

omit [Fintype C] [DecidableEq C] [Fintype D] in
theorem parallel_option [Fintype W] (T : Option W → Gate B D) :
    let f : Match (B.join (bank B W)) (bank B (Option W)) := fun _ => addPort _ _
    relabel f f (together (T none) (parallel (T ∘ some))) = parallel T := by
  ext x y
  symm
  rw [parallel, Matrix.of_apply, Fintype.prod_option]
  rfl

end Bundle

theorem parallel_empty (S : Set (Gate A D)) (T : PEmpty → Gate B D) :
    OpenCone S (bank B PEmpty) (parallel T) := by
  let f (c) : Empty × A.port c ≃ (void C).port c ⊕ (bank B PEmpty).port c :=
    Equiv.equivOfIsEmpty (Empty × A.port c) (Empty ⊕ (PEmpty × B.port c))
  let J : Block A (bank B PEmpty) (void C) Empty (Gate A D) :=
    ⟨(fun w => nomatch w),f,f⟩
  apply Shape.openCone
  refine ⟨Empty,inferInstance,_,J,(fun w => nomatch w),?_⟩
  let : Unique (State (void C) D) :=
    ⟨⟨fun _ p => nomatch p⟩,fun _ => by funext c p; nomatch p⟩
  ext x y
  simp only [parallel,Block.value,Matrix.of_apply,Fintype.sum_unique,Fintype.prod_empty]

theorem OpenCone.parallel [Fintype W] (T : W → Gate B D) (h : ∀ w, OpenCone S B (T w)) :
    OpenCone S (bank B W) (Bundle.parallel T) := by
  revert T
  refine Fintype.induction_empty_option (P := fun Z [Fintype Z] =>
    ∀ T : Z → Gate B D, (∀ w, OpenCone S B (T w)) →
      OpenCone S (bank B Z) (Bundle.parallel T)) ?_ ?_ ?_ W
  · intro X Y hY e ih T h
    let : Fintype X := Fintype.ofEquiv Y e.symm
    have a := ih (T ∘ e) (fun i => h _)
    rw [← parallel_equiv e T]
    exact a.relabel _ _
  · exact fun T _ => parallel_empty S T
  · intro X hX ih T h
    have a := ih (T ∘ some) (fun i => h _)
    rw [← parallel_option T]
    exact ((h none).together a).relabel _ _

end Holant.Cook.Directed
