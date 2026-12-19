import Holant.ClassicalRouteToralTravel
import Holant.ClassicalRouteCentralReference
import Holant.ClassicalFiniteProjective

/-! The loops at an unregistered base slot form a projective unitary
system in toral coordinates. A bounded projective period therefore gives
one mark-preserving frame with algebraic entries for all normalized loops. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Pauli.Slot.Toral

open Matrix Holant.Channel
open scoped ComplexOrder

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {B : Matrix X Y ℂ}

theorem Proportional.normalize_left (h : Proportional B) :
    ∃ c : ℂ,c ≠ 0 ∧ (c • B)ᴴ * (c • B) = 1 := by
  obtain ⟨a,ha,_,hB⟩ := h
  let z := (Real.sqrt a.re : ℂ)
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Complex.pos_iff.mp ha).1).ne'
  have e : star z * z = a := by
    rw [show star z = z from Complex.conj_ofReal _,← sq,← Complex.ofReal_pow,
      Real.sq_sqrt (Complex.nonneg_iff.mp ha.le).1]
    exact Complex.ext rfl (Complex.nonneg_iff.mp ha.le).2
  refine ⟨z⁻¹,inv_ne_zero hz,?_⟩
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,hB,smul_smul,smul_smul,
    star_inv₀,← mul_inv,e,inv_mul_cancel₀ ha.ne',one_smul]

end Holant.Pauli.Slot.Toral

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed Holant.Channel.Filtration.Local Gauge
open Slot.Toral
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection} {A : W.Diagonal r}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}

omit [DecidableEq D] in
theorem routeFrame_smul {x y : W.Point} (A : W.Diagonal r) (M : Matrix (SpaceAt x) (SpaceAt y) ℂ) (c : ℂ) :
    routeFrame A (c • M) = c • routeFrame A M := by
  simp only [routeFrame,Matrix.mul_smul,Matrix.smul_mul]

def loopForms (A : W.Diagonal r) (f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ) (x : W.Point) :
    Set (Op (SpaceAt x)) :=
  {U | Uᴴ * U = 1 ∧ ∃ M, W.Travel f x x M ∧ ∃ c : ℂ,c ≠ 0 ∧ U = c • routeFrame A M}

omit [DecidableEq D] in
theorem loopForms_system {x : W.Point} (hx : ¬W.hit f x) {e : ℕ} (he : W.Period f e) :
    FiniteForm.System (loopForms A f x) e where
  one := ⟨by simp,1,.refl _,1,one_ne_zero,by simp only [routeFrame,one_smul,Matrix.mul_one,rot_left]⟩
  unit := fun _ h => h.1
  mul := by
    rintro U ⟨hU,M,hM,c,hc,rfl⟩ T ⟨hT,L,hL,a,ha,rfl⟩
    refine ⟨_,⟨?_,M*L,hM.append hL,c*a,mul_ne_zero hc ha,?_⟩,1,(one_smul _ _).symm⟩
    · rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (c • routeFrame A M)ᴴ,hU,
        Matrix.one_mul,hT]
    rw [routeFrame_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  exponent := by
    rintro U ⟨_,M,hM,c,_,rfl⟩
    obtain ⟨a,ha⟩ := he x hx M hM
    refine ⟨c^e*a,?_⟩
    rw [smul_pow,← routeFrame_pow,ha,routeFrame_smul,smul_smul]
    simp only [routeFrame,Matrix.mul_one,rot_left]

theorem loopForms_menu (H : Pauli.Physical S) (w t : ∀ v, Directions (r.localDirections v))
    (ha : W.Dual r A) {x : W.Point} (hx : ¬W.hit (r.updated w t) x)
    {e : ℕ} (he : W.Period (r.updated w t) e) (hf : W.Flat (r.updated w t))
    {M : FiniteForm.Menu} (hM : FiniteForm.ProjectiveCover M (SpaceAt x) e) :
    ∃ U : Rot (SpaceAt x), FiniteForm.Preserves (tag A x) U.val ∧
      ∀ T, W.Travel (r.updated w t) x x T → ∃ c : ℂ,c ≠ 0 ∧
        (c • routeFrame A T).det = 1 ∧ (c • routeFrame A T)ᴴ * (c • routeFrame A T) = 1 ∧
        ∀ i j, (U.val * (c • routeFrame A T) * U.valᴴ) i j ∈ M.values := by
  have htag (T : Op (SpaceAt x)) (hT : T ∈ loopForms A (r.updated w t) x) (i j k : SpaceAt x) :
      T i k ≠ 0 → T j k ≠ 0 → tag A x i = tag A x j := by
    obtain ⟨_,L,g,c,_,rfl⟩ := hT
    intro h₁ h₂
    have hi : routeFrame A L i k ≠ 0 := fun e => h₁ (by rw [Matrix.smul_apply,e,smul_zero])
    have hj : routeFrame A L j k ≠ 0 := fun e => h₂ (by rw [Matrix.smul_apply,e,smul_zero])
    apply (tag_iff A x i j).mpr
    intro p hp
    obtain ⟨z,_,hz⟩ := (g.weights_composed H w t ha).there p hp
    exact (hz i k hi).trans (hz j k hj).symm
  obtain ⟨U,hU,hform⟩ := hM (loopForms A (r.updated w t) x) D (tag A x) (loopForms_system hx he) htag
  refine ⟨U,hU,fun T hT => ?_⟩
  obtain ⟨c,hc,hu⟩ := (routeFrame_proportional A (hT.proportional hf)).normalize_left
  obtain ⟨z,hz,h1,hd,hlist⟩ := hform (c • routeFrame A T) ⟨hu,T,hT,c,hc,rfl⟩
  refine ⟨z*c,mul_ne_zero hz hc,by rwa [← smul_smul],?_,?_⟩
  · rw [← smul_smul,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,hu,smul_smul,h1,one_smul]
  simpa only [smul_smul] using hlist

end Holant.Pauli.Sites.Selection
