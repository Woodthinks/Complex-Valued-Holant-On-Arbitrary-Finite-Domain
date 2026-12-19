import Holant.ClassicalRouteComponent
import Holant.ClassicalRouteTransportForm

/-! A common finite algebraic menu for all transitions of one actual
unregistered component. Its frames preserve the toral weight marks. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed Holant.Channel.Filtration.Local Gauge
open Slot.Toral
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection} {A : W.Diagonal r}

omit [DecidableEq D] in
theorem routeFrame_adjoint_rect {x y : W.Point} (A : W.Diagonal r) (T : Matrix (SpaceAt x) (SpaceAt y) ℂ) :
    routeFrame A Tᴴ = (routeFrame A T)ᴴ := by
  simp only [routeFrame,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem component_forms (H : Pauli.Physical S) (w t : ∀ v, Directions (r.localDirections v))
    (ha : W.Dual r A) (hf : W.Flat (r.updated w t)) (hr : W.Recurrent (r.updated w t))
    {e : ℕ} (he : 0 < e) (hp : W.Period (r.updated w t) e)
    (base : W.Unregistered (r.updated w t)) {J : Type} (p : J → W.Unregistered (r.updated w t))
    (reach : ∀ j, ∃ M, W.Travel (r.updated w t) base.val (p j).val M)
    {M : FiniteForm.Menu} (hm : FiniteForm.ProjectiveCover M (SpaceAt base.val) e) :
    ∃ F : ∀ j, Rot (SpaceAt (p j).val), (∀ j, FiniteForm.Preserves (tag A (p j).val) (F j).val) ∧
      ∀ i j (T : Matrix (SpaceAt (p i).val) (SpaceAt (p j).val) ℂ),
        W.Travel (r.updated w t) (p i).val (p j).val T → ∃ c : ℂ,c ≠ 0 ∧
          ∀ u v, (c • ((F i).val * routeFrame A T * (F j).valᴴ)) u v ∈ M.values := by
  obtain ⟨U,hU,hMenu⟩ := loopForms_menu H w t ha base.property hp hf hm
  choose L hL using reach
  choose a na ia oa using (fun j => (routeFrame_proportional A ((hL j).proportional hf)).normalize_both)
  let B := fun j => a j • routeFrame A (L j)
  have hBij (j : J) : ∃ k : SpaceAt (p j).val ≃ SpaceAt base.val, ∀ i, B j (k i) i ≠ 0 :=
    (show Channel.Filtration.Link.Map ℂ (SpaceAt (p j).val) (SpaceAt base.val) from
      ⟨B j,(B j)ᴴ,oa j,ia j⟩).matching
  choose k hk using hBij
  let F := fun j => FiniteForm.transportFrame U (B j) (ia j) (k j)
  refine ⟨F,fun j => ?_,?_⟩
  · have hw := ((hL j).weights_composed H w t ha).matches (tag_iff A base.val) (tag_iff A (p j).val)
    apply FiniteForm.transportFrame_preserves (ia j) hU _ (hk j)
    intro x x' y y' h₁ h₂
    have back (u v) (h : B j u v ≠ 0) : routeFrame A (L j) u v ≠ 0 := by
      intro eq
      apply h
      change (a j • routeFrame A (L j)) u v = 0
      rw [Matrix.smul_apply,eq,smul_zero]
    exact hw x x' y y' (back x y h₁) (back x' y' h₂)
  intro i j T hT
  obtain ⟨K,hK,z,hz,eqK⟩ := (hL j).projective_inverse hf hr base.property he hp
  let E := (routeFrame A (L i) * routeFrame A T) * (routeFrame A (L j))ᴴ
  have eqE : routeFrame A ((L i * T) * K) = z • E := by
    rw [routeFrame_mul,routeFrame_mul,eqK,routeFrame_smul,routeFrame_adjoint_rect,Matrix.mul_smul]
  have eqB : B i * routeFrame A T * (B j)ᴴ = (a i * star (a j)) • E := by
    change (a i • routeFrame A (L i)) * routeFrame A T * (a j • routeFrame A (L j))ᴴ = _
    rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  obtain ⟨c,hc,_,_,hFin⟩ := hMenu _ (((hL i).append hT).append hK)
  let b := a i * star (a j)
  have hb : b ≠ 0 := mul_ne_zero (na i) (star_ne_zero.mpr (na j))
  refine ⟨c*z/b,div_ne_zero (mul_ne_zero hc hz) hb,fun u v => ?_⟩
  change ((c*z/b) • ((F i).val * routeFrame A T * (F j).valᴴ)) u v ∈ M.values
  rw [show (F i).val * routeFrame A T * (F j).valᴴ =
    (U.val * (B i * routeFrame A T * (B j)ᴴ) * U.valᴴ).submatrix (k i) (k j) from
      FiniteForm.transportFrame_transition U (B i) (B j) (ia i) (ia j) (k i) (k j) (routeFrame A T)]
  have heq : (c*z/b) * (a i * star (a j)) = c*z := div_mul_cancel₀ _ hb
  rw [eqB,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,Matrix.submatrix_apply,Matrix.smul_apply,
    smul_smul,heq]
  have ef := hFin (k i u) (k j v)
  rw [eqE,smul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply] at ef
  exact ef

end Holant.Pauli.Sites.Selection
