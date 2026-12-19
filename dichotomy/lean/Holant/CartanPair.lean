import Holant.TransportProjection
import Mathlib.Tactic.Module

/-!
# Two self-adjoint reversals

In an incidence array the edge reversal is an involution. The sum of
the local pushes is involutive modulo the centre. It suffices to know
the action of the latter square inside a bracket.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Cartan
open LinearMap Module
open scoped RealInnerProductSpace Classical
variable {E : Type} [AddCommGroup E] [Module ℝ E]

structure Brackets (E : Type) [AddCommGroup E] [Module ℝ E] where
  op : E →ₗ[ℝ] E →ₗ[ℝ] E
  skew : ∀ x y, op x y = -op y x
  double : ∀ x y, op (op x y) x = 0 → op x y = 0
  central : ∀ x y z, op x z = 0 → op y z = 0 → op (op x y) z = 0

namespace Brackets
variable (B : Brackets E)

def centralizer (L : Submodule ℝ E) : Submodule ℝ E where
  carrier := {x | ∀ y ∈ L, B.op x y = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy z hz
    simp [hx z hz,hy z hz]
  smul_mem' := by
    intro c x hx z hz
    simp [hx z hz]

abbrev centre := B.centralizer ⊤

theorem reflect {x y : E} (h : B.op x y = 0) : B.op y x = 0 := by
  rw [B.skew,h,neg_zero]

theorem self (x : E) : B.op x x = 0 := by
  have he := B.skew x x
  have h : (2 : ℝ) • B.op x x = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp he
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

def Abelian (L : Submodule ℝ E) := L ≤ B.centralizer L

theorem Abelian.sum {B : Brackets E} {L M : Submodule ℝ E} (hl : B.Abelian L)
    (hm : B.Abelian M) (hc : M ≤ B.centralizer L) : B.Abelian (L ⊔ M) := by
  intro x hx y hy
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨w,hw,z,hz,rfl⟩ := Submodule.mem_sup.mp hy
  simp only [map_add,LinearMap.add_apply,hl hu w hw,B.reflect (hc hz u hu),hc hv w hw,
    hm hv z hz,add_zero]

theorem Abelian.line (x : E) : B.Abelian (ℝ ∙ x) := by
  intro u hu v hv
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hv
  simp [B.self]

structure Reversal (T : E →ₗ[ℝ] E) : Prop where
  anti : ∀ x y, T (B.op x y) = B.op (T y) (T x)
  square : ∀ x y, B.op (T (T x)) y = B.op x y

def Stable (T : E →ₗ[ℝ] E) (L : Submodule ℝ E) := ∀ x ∈ L, T x ∈ L

variable {B} {T U : E →ₗ[ℝ] E} {L M : Submodule ℝ E}

theorem Stable.sum (hl : Stable T L) (hm : Stable T M) : Stable T (L ⊔ M) := by
  intro x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,hl u hu,_,hm v hv,rfl⟩

theorem Reversal.preserves (h : B.Reversal T) (hl : Stable T L) :
    Stable T (B.centralizer L) := by
  intro x hx y hy
  rw [B.skew,← h.square y,← h.anti,hx _ (hl y hy),map_zero,neg_zero]

theorem Reversal.shift (h : B.Reversal T) (x : E) : T (T x) - x ∈ B.centre := by
  intro y _
  rw [map_sub,LinearMap.sub_apply,h.square,sub_self]

structure Invariant (B : Brackets E) (U T : E →ₗ[ℝ] E) (L : Submodule ℝ E) : Prop where
  comm : B.Abelian L
  switch : Stable U L
  spread : Stable T L

theorem invariant_maximal [FiniteDimensional ℝ E] (B : Brackets E) (U T : E →ₗ[ℝ] E) :
    ∃ L, Maximal (Invariant B U T) L := by
  apply (IsNoetherian.wf (inferInstance : IsNoetherian ℝ E)).exists_maximal
    {L | Invariant B U T L}
  exact ⟨⊥,bot_le,by intro x hx; simp [show x = 0 by simpa using hx],
    by intro x hx; simp [show x = 0 by simpa using hx]⟩

end Brackets
end Holant.Cartan
