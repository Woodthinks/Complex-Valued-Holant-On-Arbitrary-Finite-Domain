import Holant.ChannelFlagCommon
import Holant.ChannelFlagFiltered

/-!
# A common apartment in coordinates

Given a fixed weight z and a moving weight w in coordinates g, choose
a common frame indexed so that the first weights remain z. The new
coordinates of the second weights are a permutation of w. This works
with arbitrary ties, signs and zero-dimensional spaces.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Triangular

open Module Finset Matrix
open scoped Classical

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]


open Fiber

section

variable {V : Type} [AddCommGroup V] [Module K V] {x : Flag K V}
  {b d : Basis D K V}

omit [Fintype D] [DecidableEq D] in
theorem relabel (e : Equiv.Perm D) (h : Adapted x d) :
    Adapted x (d.reindex e) := by
  intro v i hi
  rw [Basis.repr_reindex_apply] at hi
  rw [Basis.reindex_apply]
  exact h v _ hi

omit [DecidableEq D] in
theorem reframe (hb : Adapted x b) (hd : Adapted x d) :
    ∃ e : Equiv.Perm D, ∀ i, x.ht (d.reindex e i) = x.ht (b i) := by
  obtain ⟨e,he⟩ := matching b d
  refine ⟨e,fun i => ?_⟩
  rw [Basis.reindex_apply,(hb.preserve hd he _).symm,Equiv.apply_symm_apply]

omit [DecidableEq D] in
theorem normalized (b : Basis D K V) (z : D → ℝ) :
    ∃ (x : Flag K V) (r : ℝ), 0 < r ∧ Adapted x b ∧ ∀ i, x.ht (b i) = r * z i := by
  obtain ⟨r,hr,hb⟩ := Physical.shrink (fun _ : Unit => z)
  exact ⟨frame b _ (hb ()),r,hr,frame_adapted _ _ _,frame_at _ _ _⟩

theorem composite (b c d : Basis D K V) :
    transition b d = transition c d * transition b c :=
  Units.ext (d.toMatrix_mul_toMatrix c b).symm

end

theorem bruhat (z w : D → ℝ) (g : (Matrix D D K)ˣ) :
    ∃ (v : D → ℝ) (l r : (Matrix D D K)ˣ), g = l*r ∧ Iso v w l ∧ Iso z z r := by
  let b := Pi.basisFun K D
  obtain ⟨c,rfl⟩ := transition_surj b g
  obtain ⟨x,t,ht,hb,hx⟩ := normalized b z
  obtain ⟨y,s,hs,hc,hy⟩ := normalized c w
  obtain ⟨d,hx₁,hy₁⟩ := common_split hb hc
  obtain ⟨e,he⟩ := reframe hb hx₁
  have hx₂ := relabel e hx₁
  have hy₂ := relabel e hy₁
  obtain ⟨p,hp⟩ := matching c (d.reindex e)
  refine ⟨fun i => w (p i),transition (d.reindex e) c,transition b (d.reindex e),
    composite _ _ _,iso_transition hy₂ hc hs ?_ hy,iso_transition hb hx₂ ht hx ?_⟩
  · exact fun i => (hc.preserve hy₂ hp i).symm.trans (hy _)
  · exact fun i => (he i).trans (hx i)

end Triangular

namespace Packed

open Physical (Group)
open Triangular

theorem reduce_pair {K C D : Type} [Field K] [Fintype D] [DecidableEq D] (z w : C → D → ℝ) (g : Group K C D) :
    ∃ (v : C → D → ℝ) (l r : Group K C D), g = l*r ∧ Filtered v w l ∧ Filtered z z r := by
  choose v l r h using fun c => bruhat (z c) (w c) (g c)
  exact ⟨v,l,r,funext (fun c => (h c).1),fun c => (h c).2.1,fun c => (h c).2.2⟩

end Packed

end Holant.Channel.Filtration