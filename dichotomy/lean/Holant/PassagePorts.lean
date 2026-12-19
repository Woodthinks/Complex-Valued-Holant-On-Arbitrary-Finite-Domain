import Holant.PassageModes
import Holant.PassageWire
import Holant.ChannelFlagDualFrame

/-! Both ports of an edge give the same wire, after one conjugation
and a permutation of the active indices. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Holant.Pauli.Sites
open Matrix Channel Cook.Directed Conditional Change Assembly Gauge
open Holant.Pauli.Torus
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {A : Cook.Directed.Bundle C} {S : Set (Gate A D)}
  [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  [Nonempty D] (N : Sites S I (fun _ => D))

namespace Toral
open Holant.Cartan.Network
variable {N} (r : N.Toral) {J : Type} (pin : (Σ v,I v) ≃ J × Bool)

open Change.Torus Holant.Cartan Finset

open Passage Channel.Passage
abbrev fibre (c : J) := N.Kept (pin.symm (c,false))

def wire (c : J) : Wire C D D (fibre (N := N) pin c) (r.mode pin c) :=
  let p := pin.symm (c,false)
  { P := N.position p
    U := N.rotated r.Q p
    iso := N.rotated_iso _ _
    rho := Matrix.diagonal fun i => (r.freq p i : ℂ)
    pos := Matrix.PosDef.diagonal (fun i => Complex.pos_iff.mpr ⟨r.freq_pos _ i,rfl⟩)
    mass := by rw [Matrix.trace_diagonal,← Complex.ofReal_sum,r.freq_sum,Complex.ofReal_one]
    symmetric := Matrix.diagonal_transpose _
    signal := fun x => Matrix.diagonal fun i => (x.val (r.a p i) : ℂ)
    flip := fun _ => Matrix.diagonal_transpose _
    faithful := by
      intro x y he
      apply Subtype.ext
      apply Weight.onLabels_inj (U := toral (N.returnSet p) (r.Q p)) (a := r.a p)
        x.property.1 y.property.1
      intro i
      have h := congrArg (fun m : Op (N.Kept p) => m i i) he
      simpa using h }

def Across (p q : Σ v,I v) :=
  ∃ e : N.Kept p ≃ N.Kept q, (∀ i, r.freq q (e i) = r.freq p i) ∧
    (∀ i, r.a q (e i) = r.a p i) ∧
    (∀ d i, N.rotated r.Q q d (e i) = star (N.rotated r.Q p d i))

variable {pin} {r}
theorem Across.rev {p q : Σ v,I v} (ht : r.Across p q) : r.Across q p := by
  obtain ⟨e,h₁,h₂,h₃⟩ := ht
  refine ⟨e.symm,fun i => ?_,fun i => ?_,fun d i => ?_⟩
  · rw [← h₁,e.apply_symm_apply]
  · rw [← h₂,e.apply_symm_apply]
  rw [← show N.rotated r.Q q d (e (e.symm i)) = _ from congrArg (N.rotated r.Q q d)
    (e.apply_symm_apply i),h₃,star_star]

variable (r) (he : ∀ p, N.e p = Equiv.refl D) (h : Aligned N.sides pin)
include he in
theorem across (p : Σ v,I v) : r.Across p (N.σ p) := by
  have hsrc (t : N.Sources) : r.Across t.val (N.σ t.val) := by
    refine ⟨N.orientedEquiv t,fun i => ?_,r.names.opposite t,fun d i => ?_⟩
    · have ht := congrFun (r.frames.balance t) (N.orientedEquiv t i)
      exact ht.trans (congrArg (r.freq t.val) ((N.orientedEquiv t).symm_apply_apply i))
    have ht := N.rotated_column r.Q r.frames.2 t d i
    rw [he] at ht
    exact ht
  obtain ⟨k,rfl⟩ := N.sides.surjective p
  cases k with
  | inl t => exact hsrc t
  | inr t =>
    change r.Across (N.σ t.val) (N.σ (N.σ t.val))
    rw [N.invol]
    exact (hsrc t).rev

include h in
theorem other_pin (p : Σ v,I v) : pin (N.σ p) = ((pin p).1,!(pin p).2) := by
  obtain ⟨k,rfl⟩ := N.sides.surjective p
  cases k with
  | inl t => exact h t
  | inr t =>
    change pin (N.σ (dst N.sides t)) = ((pin (dst N.sides t)).1,!(pin (dst N.sides t)).2)
    rw [h t]
    change pin (N.σ (N.σ t.val)) = ((pin t.val).1,!!(pin t.val).2)
    rw [N.invol,Bool.not_not]

include h he in
theorem read_port (p : Σ v,I v) :
    ∃ (b : Bool) (e : N.Kept (pin.symm ((pin p).1,false)) ≃ N.Kept p),
      Placement.Order ((r.wire pin (pin p).1).place b) (N.position p) (Equiv.refl D) ∧
      (∀ i, r.freq p (e i) = r.freq (pin.symm ((pin p).1,false)) i) ∧
      (∀ i, r.a p (e i) = r.a (pin.symm ((pin p).1,false)) i) ∧
      (∀ d i, N.rotated r.Q p d (e i) = (r.wire pin (pin p).1).frame b d i) := by
  let q := pin.symm ((pin p).1,false)
  have hp : p = q ∨ p = N.σ q := by
    have hq : pin q = ((pin p).1,false) := pin.apply_symm_apply _
    cases hb : (pin p).2 with
    | false => exact .inl (pin.injective (Prod.ext (by rw [hq]) (by rw [hq,hb])))
    | true =>
      right
      apply pin.injective
      rw [other_pin h,hq]
      exact Prod.ext rfl hb
  suffices ∀ p', p' = q ∨ p' = N.σ q →
      ∃ (b : Bool) (e : N.Kept q ≃ N.Kept p'),
      Placement.Order ((r.wire pin (pin p).1).place b) (N.position p') (Equiv.refl D) ∧
      (∀ i, r.freq p' (e i) = r.freq q i) ∧ (∀ i, r.a p' (e i) = r.a q i) ∧
      (∀ d i, N.rotated r.Q p' d (e i) = (r.wire pin (pin p).1).frame b d i) from this _ hp
  rintro _ (rfl|rfl)
  · exact ⟨false,Equiv.refl _,⟨fun _ => Equiv.refl _,fun _ _ => rfl⟩,
      fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  obtain ⟨e,hf,ha,hu⟩ := r.across he q
  exact ⟨true,e,he q ▸ N.dual q,hf,ha,hu⟩

end Toral
end Holant.Pauli.Sites
