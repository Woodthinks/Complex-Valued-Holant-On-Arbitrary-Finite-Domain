import Holant.CartanEigen
import Holant.CartanPlane

/-!
# Compatible maximal abelian subspaces

The anticommutator of the two reversals is symmetric. On the extra
centralizing directions it supplies an invariant line or plane.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Cartan.Brackets
open LinearMap Module
open scoped RealInnerProductSpace Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {L M : Submodule ℝ E} {U T : E →ₗ[ℝ] E}

theorem compatible {B : Brackets E} (hu : B.Reversal U) (ht : B.Reversal T)
    (hs : U.IsSymmetric) (hts : T.IsSymmetric) (hi : ∀ x, U (U x) = x) :
    ∃ L, B.centralizer L = L ∧ Stable U L ∧ Stable T L := by
  obtain ⟨L,h⟩ := invariant_maximal B U T
  refine ⟨L,le_antisymm ?_ h.1.comm,h.1.switch,h.1.spread⟩
  by_contra hn
  let M := B.centralizer L ⊓ Lᗮ
  have step {F : E →ₗ[ℝ] E} (ha : B.Reversal F) (hb : F.IsSymmetric) (hc : Stable F L) :
      Stable F M := fun x hx =>
    ⟨ha.preserves hc x hx.1,hc.complement hb x hx.2⟩
  obtain ⟨x,a,e,hx,hne,he,ha,hee⟩ := select_pair hs hts hi
    (step hu hs h.1.switch) (step ht hts h.1.spread) (inside h.1.comm hn)
  have hl := enlarge h ht hu hx.1 he ha hee
  exact hne (inner_self_eq_zero.mp ((L.mem_orthogonal x).mp hx.2 x hl))

end Holant.Cartan.Brackets

namespace Holant.Cartan
open Brackets
variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {U T : E →ₗ[ℝ] E}

theorem simultaneous (C : InnerProductSpace.Core ℝ E) {B : Brackets E}
    (hu : B.Reversal U) (ht : B.Reversal T)
    (hs : ∀ x y, C.inner (U x) y = C.inner x (U y))
    (hts : ∀ x y, C.inner (T x) y = C.inner x (T y)) (hi : ∀ x, U (U x) = x) :
    ∃ L, B.centralizer L = L ∧ Stable U L ∧ Stable T L := by
  let : NormedAddCommGroup E := C.toNormedAddCommGroup
  let : InnerProductSpace ℝ E := InnerProductSpace.ofCore C.toCore
  exact compatible hu ht hs hts hi

end Holant.Cartan
