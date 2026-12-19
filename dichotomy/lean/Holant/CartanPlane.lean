import Holant.CartanPair

/-! A two-dimensional extension of a common invariant abelian subspace. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Cartan
open LinearMap Module
open scoped RealInnerProductSpace Classical
variable {E : Type} [AddCommGroup E] [Module ℝ E]

namespace Brackets
variable {B : Brackets E} {L : Submodule ℝ E} {U T : E →ₗ[ℝ] E}

theorem line_le {x : E} (hx : x ∈ L) : ℝ ∙ x ≤ L :=
  Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)

theorem includes_center (h : Maximal (Invariant B U T) L)
    (hu : B.Reversal U) (ht : B.Reversal T) : B.centre ≤ L := by
  have he : B.Abelian B.centre := fun _ hx y _ => hx y trivial
  have hh : Invariant B U T (L ⊔ B.centre) :=
    ⟨h.1.comm.sum he (fun _ hx y _ => hx y trivial),
      h.1.switch.sum (hu.preserves (fun _ _ => trivial)),
      h.1.spread.sum (ht.preserves (fun _ _ => trivial))⟩
  exact le_sup_right.trans (h.2 hh le_sup_left)

theorem includes_fixed (h : Maximal (Invariant B U T) L) {z : E}
    (hz : z ∈ B.centralizer L) (hu : U z = z) (ht : T z = z) : z ∈ L := by
  have stable {F : E →ₗ[ℝ] E} (hf : F z = z) : Stable F (ℝ ∙ z) := by
    intro x hx
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rwa [map_smul,hf]
  have hh : Invariant B U T (L ⊔ ℝ ∙ z) :=
    ⟨h.1.comm.sum (Abelian.line B _) (line_le hz),
      h.1.switch.sum (stable hu),h.1.spread.sum (stable ht)⟩
  exact h.2 hh le_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z))

theorem fixed_bracket (h : Maximal (Invariant B U T) L) (ht : B.Reversal T)
    (hu : B.Reversal U) {x : E} {a e : ℝ} (hx : x ∈ B.centralizer L)
    (he : U x = e • x) (ha : U (T x) = a • x - e • T x) (hs : e*e = 1) :
    B.op x (T x) = 0 := by
  have hz : B.op x (T x) ∈ B.centralizer L :=
    fun y hy => B.central _ _ _ (hx _ hy) (ht.preserves h.1.spread x hx _ hy)
  have h1 : U (B.op x (T x)) = B.op x (T x) := by
    simp only [hu.anti,he,ha,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,
      B.self,smul_zero,zero_sub,smul_neg,smul_smul,hs,one_smul]
    exact (B.skew x _).symm
  have h2 : T (B.op x (T x)) = B.op x (T x) := by rw [ht.anti,ht.square]
  exact B.double _ _ (B.reflect (hx _ (includes_fixed h hz h1 h2)))

theorem enlarge (h : Maximal (Invariant B U T) L) (ht : B.Reversal T)
    (hu : B.Reversal U) {x : E} {a e : ℝ} (hx : x ∈ B.centralizer L)
    (he : U x = e • x) (ha : U (T x) = a • x - e • T x) (hs : e*e = 1) :
    x ∈ L := by
  have hx' : T x ∈ B.centralizer L := ht.preserves h.1.spread x hx
  have hb := fixed_bracket h ht hu hx he ha hs
  let N := L ⊔ (ℝ ∙ x ⊔ ℝ ∙ T x)
  have hN : B.Abelian N := by
    apply h.1.comm.sum
    · apply (Abelian.line B x).sum (Abelian.line B (T x))
      apply line_le
      intro z hz
      obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hz
      rw [map_smul,B.reflect hb,smul_zero]
    exact sup_le (line_le hx)
      (line_le hx')
  have hL : L ≤ N := le_sup_left
  have nx : x ∈ N := Submodule.mem_sup_right (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x))
  have nt : T x ∈ N := Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (T x)))
  have stable {F : E →ₗ[ℝ] E} (hf : Stable F L) (fx : F x ∈ N) (ft : F (T x) ∈ N) :
      Stable F N := by
    have hk : N ≤ N.comap F := sup_le (fun y hy => hL (hf _ hy))
      (sup_le (line_le fx) (line_le ft))
    exact fun _ hz => hk hz
  have hU := stable h.1.switch (he.symm ▸ N.smul_mem e nx)
    (ha.symm ▸ N.sub_mem (N.smul_mem a nx) (N.smul_mem e nt))
  have hs' := hL (includes_center h hu ht (ht.shift x))
  have hT := stable h.1.spread nt (by simpa using N.add_mem hs' nx)
  exact h.2 (show Invariant B U T N from ⟨hN,hU,hT⟩) hL nx

end Brackets
end Holant.Cartan
