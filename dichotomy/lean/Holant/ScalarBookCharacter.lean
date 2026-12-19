import Holant.ChannelFlagBooksChoices
import Holant.ScalarCriterion
import Holant.ScalarUnwind

/-! The character of a closed contraction separates into the characters of
its occupied local phase factors when the normalized contraction is a unit. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Many.Local
open Matrix
open scoped Classical

variable {E V D : Type} {I : V → Type}
  [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)] [Fintype D] [DecidableEq D]
  (pin : (Σ v, I v) ≃ E × Bool)

omit [Fintype E] [DecidableEq E] [DecidableEq V]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)] [Fintype D] [DecidableEq D] in
theorem tensor_smul_sites (g : ∀ v, (I v → D) → ℂ) (a : V → ℂ) :
    tensor pin (fun v => a v • g v) = (∏ v, a v) • tensor pin g := by
  ext x y
  exact Finset.prod_mul_distrib

open PhaseFlow Pauli.Display

omit [DecidableEq V] [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)] [DecidableEq D] in
theorem order_trace_smul_sites {k : Type} [Field k] (ν : Descent.Place k)
    {p : ℕ} [CharP k p] (hp : p.Prime) (hν : ν.Rational p)
    (g : ∀ v, (I v → D) → ℂ) (a : V → ℂ) (ha : ∀ v, a v ≠ 0)
    (hn : trace (tensor pin fun v => a v • g v) ≠ 0)
    (hu : trace (tensor pin g) ≠ 0 → ν.A.valuation (trace (tensor pin g)) = 1) :
    Character.order ν hp (trace (tensor pin fun v => a v • g v)) =
      ∑ v, Character.order ν hp (a v) := by
  rw [tensor_smul_sites, Matrix.trace_smul, smul_eq_mul] at hn ⊢
  have hg := right_ne_zero_of_mul hn
  have hprod := left_ne_zero_of_mul hn
  rw [(Character.order ν hp).mul hprod hg, (zero_order ν hp hν hg).mpr (hu hg),
    add_zero, (Character.order ν hp).prod ha]

end Holant.Many.Local

namespace Holant.Pauli.Sites.Selection
open Matrix Many.Local PhaseFlow Display
open Channel Gauge Conditional Slot Change Assembly Cook.Directed
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} [DecidableEq D] {W : N.Selection}

namespace Plan.Viewed
open Channel.Filtration.Physical (Input)

variable {F : W.Slots} {f : Input ℂ D I} {L : Set ℂ} {v : V}

def Book.phaseFree (b : Book F f L v) (a : Occupied W f v) : (I v → D) → ℂ :=
  W.localChart v a.val *ᵥ ((CutProfile.productFrame (rowFrame F v a.val))ᴴ *ᵥ b.g a)

omit [DecidableEq D] in
theorem Book.phase_ne_zero (b : Book F f L v) (a : Occupied W f v) :
    b.κ a ≠ 0 :=
  right_ne_zero_of_mul ((b.phase a).trans_ne one_ne_zero)

omit [DecidableEq D] in
theorem Book.project_eq_phase_smul (b : Book F f L v) (a : Occupied W f v) :
    Conditional.project (W.E v) (f v) a.val = b.κ a • b.phaseFree a := by
  have hu := kron_iso (fun i => (rowFrame F v a.val i).val)
    (fun i => Matrix.mem_unitaryGroup_iff'.mp (rowFrame F v a.val i).property)
  have he : ket F f v a.val = b.κ a • b.g a := funext (b.form a)
  have h := congrArg ((CutProfile.productFrame (rowFrame F v a.val))ᴴ *ᵥ ·) he
  rw [ket, Matrix.mulVec_mulVec, hu, Matrix.one_mulVec, Matrix.mulVec_smul] at h
  rw [← Slot.Array.restore (W.grids v) (f v), Book.phaseFree, ← Matrix.mulVec_smul, ← h]

end Plan.Viewed

variable {E Z : Type} [Fintype E] [DecidableEq E] [Fintype Z] [DecidableEq Z]
  {U A : Z → Type} [∀ z, Fintype (U z)] [∀ z, DecidableEq (U z)]
  {pin : (Σ z, U z) ≃ E × Bool} {s : E → Σ v, I v}
  {Q : ∀ z, U z → Placement C D D} {f : ∀ z, (U z → D) → ℂ}
  {g g₀ : ∀ z, A z → (U z → D) → ℂ} {P : Network (fun e => W.J (s e)) A}
  [Nonempty E] [∀ z, Fintype (A z)]

theorem character_factor_of_unit_branch_contractions (r : N.Toral)
    (R : P.Branches pin (fun e => (W.item (s e)).E) f g)
    (H : Physical S) (h : Tied pin (fun e => N.position (s e)) Q)
    (hf : ∀ z, Available (Q z) S (f z))
    (hπ : ∀ e, Function.Surjective (P.label e false))
    {p₀ : Cell A → ℝ} (hbal : P.Balanced p₀)
    {k : Type} [Field k] (ν : Descent.Place k) {p : ℕ} [CharP k p]
    (hp : p.Prime) (hν : ν.Rational p) (κ : ∀ z, A z → ℂ)
    (hn : ∀ z a, κ z a ≠ 0) (hg : ∀ z a, g z a = κ z a • g₀ z a)
    (hu : ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
      (edge : E → Equiv.Perm Ω) (x : Ω → ∀ z, A z),
      (∀ q e, P.label e true (x (edge e q) (P.site e true)) =
        P.label e false (x q (P.site e false))) →
      let t₀ := trace (tensor (liftPin pin edge) (fun z => g₀ z.2 (x z.1 z.2)))
      t₀ ≠ 0 → ν.A.valuation t₀ = 1) :
    P.Factor (fun e => W.block r (s e)) (fun a => Character.order ν hp (κ a.1 a.2)) := by
  apply W.character_factor r R H h hf hπ hbal (Character.order ν hp)
  intro Ω _ _ _ edge x hx
  dsimp only
  simp_rw [hg]
  intro ht
  have he := order_trace_smul_sites (liftPin pin edge) ν hp hν
    (fun z => g₀ z.2 (x z.1 z.2)) (fun z => κ z.2 (x z.1 z.2))
    (fun z => hn z.2 (x z.1 z.2)) ht (hu Ω edge x hx)
  rwa [Fintype.sum_prod_type] at he

end Holant.Pauli.Sites.Selection
