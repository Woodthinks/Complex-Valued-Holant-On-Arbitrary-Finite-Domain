import Holant.ChannelFlagSelected
import Holant.ChannelFlagExtendBasis
import Holant.SharedApplied

/-!
# Physical availability of all masks selected by the chart

The ratio limit is taken on the occupied coordinate space at each
incidence. Expanding back to the original space gives an available
unary operator on that incidence even when the support is proper.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace Holant.Pauli.Sites.Toral
open Matrix Channel Cook.Directed Conditional Change Assembly Gauge
open Holant.Pauli.Torus Holant.Cartan.Network
open scoped MatrixOrder ComplexOrder Kronecker Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {A : Cook.Directed.Bundle C} {S : Set (Gate A D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  [Nonempty D] {N : Sites S I (fun _ => D)} (r : N.Toral)
  {J : Type} [Fintype J] {pin : (Σ v,I v) ≃ J × Bool}
  {s : (Σ v,r.tuples v) → ℚ} (H : (r.P pin).Selection (r.prices pin) s)

def priceMask (p : Σ v,I v) (d : D) : Prop :=
  (r.P pin).survives H.m (pin p).1 (r.name pin (pin p).1 d)

def switch (p : Σ v,I v) (x : N.Kept p) : ℂ :=
  if r.priceMask H p (N.code p x) then 1 else 0

def cut (p : Σ v,I v) := Corners.rotateDiagonal (r.Q p) (r.switch H p)

def gate (p : Σ v,I v) := Channel.expand (N.inclusion p) (r.cut H p)

variable [DecidableEq D]

theorem available (h : Aligned N.sides pin) (hp : Physical S)
    (hs : Weight.lift s ∈ Weight.Pattern.variations r.values) (p : Σ v,I v) :
    (N.position p).Allows S (r.gate H p) := by
  rcases p with ⟨v,i⟩
  let a := Sigma.mk v i
  have h₁ : 1 ∈ N.returnSet a := returns.one (N.oriented a).gate
  have hm : ∀ X ∈ N.returnSet a, ∀ Y ∈ N.returnSet a, X * Y ∈ N.returnSet a :=
    fun _ hx _ hy => returns.mul (N.oriented a).iso hx hy
  let name (x : N.Kept a) := r.name pin (pin a).1 (N.code a x)
  have ha (x : N.Kept a) : ∃ y, (r.P pin).label v i y = name x := by
    obtain ⟨t,ht⟩ := r.attained v i x
    refine ⟨t,?_⟩
    change r.a ⟨v,i⟩ (t.val i) = r.name pin (pin a).1 (N.code a x)
    rw [r.name_code h a,ht]
  change r.cut H a ∈ N.returnSet a
  exact returns.closed (H.projector (r.law hp h) hs v i h₁ hm (r.Q a) name ha
    (fun q hq => r.tangent h a q hq))

omit [DecidableEq D] [Fintype J] in
theorem gate_rotated (p : Σ v,I v) :
    r.gate H p * N.rotated r.Q p = N.rotated r.Q p * Matrix.diagonal (r.switch H p) := by
  have hi : (N.inclusion p)ᴴ * N.inclusion p = 1 := (N.oriented p).iso
  unfold gate cut rotated
  simp only [Channel.expand,Corners.rotateDiagonal,Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (N.inclusion p)ᴴ,hi,Matrix.one_mul,rot_left,Matrix.mul_one]

end Holant.Pauli.Sites.Toral