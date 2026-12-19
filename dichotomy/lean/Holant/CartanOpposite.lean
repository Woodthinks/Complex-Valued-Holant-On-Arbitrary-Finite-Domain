import Holant.CartanSites
import Holant.CartanChoice

/-! Compatible local choices in matrix coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Torus
open Matrix Channel Change Conditional Holant.Cartan Holant.Cartan.Network
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {V J : Type} {I : V → Type}
    [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
    {K : (Σ v, I v) → Type} [∀ p, Fintype (K p)] [∀ p, Nonempty (K p)]
    [∀ p, DecidableEq (K p)]
    {R : ∀ p, Set (Op (K p))} {g : LocalKet I K}
    {s : J ⊕ J ≃ (Σ v, I v)}
    {e : ∀ j, K (src s j) ≃ K (dst s j)}

namespace System
variable {L : System R g s e} (T : L.Choices)

def localChoice (v : V) : Choice (fun i => R ⟨v,i⟩) (g v) where
  site := L.spot v
  T := T.U v
  max := T.full v
  push := T.push v

def torus (p : Σ v,I v) : Submodule ℝ (Op (K p)) :=
  (localChoice T p.1).torus p.2

theorem opposite (j : J) (M : Op (K (src s j))) :
    mirror (e j) M ∈ torus T (dst s j) ↔ M ∈ torus T (src s j) := by
  constructor
  · rintro ⟨y,hy,h⟩
    let a := (L.link j).swap.symm y
    have ha : (L.link j).swap a = y := LinearEquiv.apply_symm_apply _ _
    have hx : a ∈ T.U (src s j).1 (src s j).2 := by
      apply (T.edge j a).mp
      exact ha.symm ▸ hy
    refine ⟨a,hx,?_⟩
    change y.val = mirror (e j) M at h
    change mirror (e j).symm y.val = _
    rw [h,mirror_back]
  rintro ⟨x,hx,rfl⟩
  exact ⟨(L.link j).swap x,(T.edge j x).mpr hx,rfl⟩

end System
end Holant.Pauli.Torus
