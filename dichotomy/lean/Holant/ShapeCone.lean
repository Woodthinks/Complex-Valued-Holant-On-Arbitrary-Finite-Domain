import Holant.ShapeField
import Holant.ShapeTensor

/-! Closing the elementary wiring operations under simultaneous powers. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Bundle Holant.Interpolation Matrix
variable {C D : Type} {A B H : Bundle C}
variable [Fintype C] [DecidableEq C] [Fintype D]
variable {S : Set (Gate A D)} {M : Gate B D} {N : Gate H D}

namespace OpenCone

theorem relabel (h : OpenCone S B M) (f g : Match B H) :
    OpenCone S H (Bundle.relabel f g M) := by
  apply cone_substitution (f := fun v => tab (Bundle.relabel f g (mat v)))
    (fun _ => Regular.var _) (fun _ _ a => ⟨a,rfl⟩) _ h
  rintro _ ⟨U,hu,rfl⟩
  exact Shape.openCone (Shape.relabel hu f g)

theorem close {M : Gate (B.join H) D} (h : OpenCone S (B.join H) M) :
    OpenCone S B (Bundle.close H M) := by
  apply cone_substitution (f := fun v => tab (Bundle.close (A := B) H (mat v))) _ _ _ h
  · intro p
    exact Regular.sum fun z => Regular.var (merge p.1 z,merge p.2 z)
  · intro v _ a
    refine ⟨a,?_⟩
    funext p
    simp only [tab,Bundle.close,Matrix.of_apply,mat,Pi.smul_apply,Finset.smul_sum]
  · rintro _ ⟨U,hu,rfl⟩
    exact Shape.openCone (Shape.close hu)

theorem together (h : OpenCone S B M) (k : OpenCone S H N) :
    OpenCone S (B.join H) (Bundle.together M N) := by
  let e := separate B H D
  apply cone_substitution (f := fun v => tab (Bundle.together (B := H) (A := B) (mat v) N)) _ _ _ h
  · intro p
    exact (Regular.var ((e p.1).1,(e p.2).1)).mul (Regular.const _)
  · intro v _ a
    refine ⟨a,?_⟩
    funext p
    simp only [tab,Bundle.together,Matrix.of_apply,mat,Pi.smul_apply,smul_eq_mul,mul_assoc]
  · rintro _ ⟨U,hu,rfl⟩
    change OpenCone S (B.join H) (Bundle.together U N)
    apply cone_substitution (f := fun v => tab (Bundle.together (B := H) U (mat v))) _ _ _ k
    · intro p
      exact (Regular.const _).mul (Regular.var ((e p.1).2,(e p.2).2))
    · intro v _ a
      refine ⟨a,?_⟩
      funext p
      simp only [tab,Bundle.together,Matrix.of_apply,mat,Pi.smul_apply,smul_eq_mul]
      rw [mul_left_comm]
    · rintro _ ⟨V,hv,rfl⟩
      exact Shape.openCone (Shape.together hu hv)

theorem mul {N : Gate B D} (h : OpenCone S B M) (g : OpenCone S B N) :
    OpenCone S B (M*N) := by
  rw [← close_mul]
  exact ((h.together g).relabel _ _).close

end OpenCone
end Holant.Cook.Directed
