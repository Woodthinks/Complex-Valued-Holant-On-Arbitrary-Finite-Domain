import Holant.ScalarVisible
import Holant.ScalarControlled
import Holant.ScalarGlobal

/-! Detection of the two incidence terms and the toral term from
the character of every nonzero closed contraction. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open ClassicalSum
open Matrix Finset Channel Conditional Gauge Corners Mixing Interpolation Change Assembly
attribute [local instance] tupleSort Family.tupleEq
open Cook.Directed
open scoped MatrixOrder ComplexOrder Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} (W : N.Selection) (r : N.Toral) [DecidableEq D]


open Many.Local PhaseFlow
variable {E Z : Type} [Fintype E] [DecidableEq E] [Fintype Z] [DecidableEq Z]
    {U A : Z → Type} [∀ z,Fintype (U z)] [∀ z,DecidableEq (U z)]
    {pin : (Σ z,U z) ≃ E × Bool} {s : E → Σ v,I v}
    {Q : ∀ z,U z → Placement C D D} {f : ∀ z,(U z → D) → ℂ}
    {g : ∀ z,A z → (U z → D) → ℂ} {P : Network (fun e => W.J (s e)) A}
    
variable [Nonempty E] [∀ z,Fintype (A z)]
    (R : P.Branches pin (fun e => (W.item (s e)).E) f g)

include R in
theorem character_factor (H : Physical S) (h : Tied pin (fun e => N.position (s e)) Q)
    (hf : ∀ z, Available (Q z) S (f z))
    (hπ : ∀ e, Function.Surjective (P.label e false))
    {p : Cell A → ℝ} (hp : P.Balanced p)
    (χ : Display.Character) (u : Cell A → ℝ)
    (hc : ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
      (edge : E → Equiv.Perm Ω) (x : Ω → ∀ z,A z),
      (∀ q e, P.label e true (x (edge e q) (P.site e true)) =
        P.label e false (x q (P.site e false))) →
      let T := tensor (liftPin pin edge) (fun z => g z.2 (x z.1 z.2))
      trace T ≠ 0 → χ (trace T) = ∑ q, ∑ z, u ⟨z,x q z⟩) :
    P.Factor (fun e => W.block r (s e)) u := by
  obtain ⟨d,n,hd,hn,hr⟩ := P.tests hp
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨F⟩ := P.regular hn
  obtain ⟨a,ha,_,hvis⟩ := F.visible_size R le_rfl le_rfl
  have : NeZero a.n := ⟨ha.ne'⟩
  let F' := F.refineBy a
  let b : Fin d := ⟨0,hd⟩
  obtain ⟨m,hm,_,Y,hY,hcY⟩ := W.controlled F' R H h hf ⟨none,b,hvis none b⟩
  refine W.global_character r F' H χ hπ (fun t => (hn t).1) hr hm hY ?_
  intro t i
  rw [hcY]
  refine ⟨pow_ne_zero _ (hvis t i),?_⟩
  rw [χ.pow (hvis t i), nsmul_eq_mul]
  exact congrArg ((m:ℝ) * ·) (hc _ F'.edge (F'.word t i) (F'.paired t i) (hvis t i))

end Holant.Pauli.Sites.Selection
