import Holant.ChannelFlagScanClosed

/-!
# Replacing the scalar of each total label tuple before replay

The test changes see all total labels as distinct invariant summands.
Multiplying each summand by an integral scalar therefore preserves every
one-sided support inequality. The two scalars used on the ket and bra
may differ, which avoids using any involution in the residue field.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Channel.Filtration

open Matrix Finset Controlled Pauli Descent
open scoped Classical
variable {k C V D : Type} {I : V → Type} [Field k] [Fintype D] [DecidableEq D]
    [Fintype V] [DecidableEq V] [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
    {pin : (Σ u,I u) ≃ C × Bool} {p : C → D → D}
    {v : Place k} {h z : Physical.Input ℂ D I} {f d : Physical.Input k D I}

namespace Local

omit [DecidableEq D] [Fintype V] [DecidableEq V] in
theorem Safe.mask {J : Type} [Fintype J] [DecidableEq J] {A : Family k J D}
    {q : J → D → D} {x : Data k J D} {w : J → D → ℝ}
    (hs : Safe (action A x) w) (ha : ∀ i,Fiber.Stays (q i) (A i)) (a : Data k J D) :
    Safe (action A (fun y => a (labels q y) * x y)) w := by
  intro y hy
  apply hs
  have e : action A (fun t => a (labels q t) * x t) y = a (labels q y) * action A x y := by
    simp only [action,mul_sum]
    refine sum_congr rfl fun t _ => ?_
    by_cases ht : kernel A y t = 0
    · simp [ht]
    have eq : labels q y = labels q t :=
      funext fun i => ha i _ _ (fun e => ht (prod_eq_zero (mem_univ i) e))
    rw [eq,mul_left_comm]
  rw [e] at hy
  exact right_ne_zero_of_mul hy

end Local

namespace ReplayOp

omit [Fintype V] [DecidableEq V] in
theorem Models.mask {Y : Type} [Fintype Y] [DecidableEq Y] {A : Op ℂ Y} {g l : Y → k}
    (ha : Models v A (vecMulVec g l)) (a b : Y → v.A) :
    Models v (fun i j => v.A.subtype (a i) * A i j * v.A.subtype (b j))
      (vecMulVec (fun i => v.reduce (a i) * g i) (fun j => v.reduce (b j) * l j)) := by
  obtain ⟨E,rfl,r,hr⟩ := ha
  refine ⟨(fun i j => a i * E i j * b j),?_,r,?_⟩
  · ext i j
    change v.A.subtype (a i * E i j * b j) = v.A.subtype (a i) * v.A.subtype (E i j) * v.A.subtype (b j)
    simp
  ext i j
  have he : v.reduce (E i j) = r * (g i * l j) := congrFun (congrFun hr i) j
  change v.reduce (a i * E i j * b j) = r * (v.reduce (a i) * g i * (v.reduce (b j) * l j))
  rw [map_mul,map_mul,he]
  ring

def Tint (pin : (Σ u,I u) ≃ C × Bool) (p : C → D → D)
    (v : Place k) (h z : Physical.Input ℂ D I) : Prop :=
  ∃ a b : Physical.Input v.A D I, ∀ w x,
    z w x = v.A.subtype (a w (Physical.kind pin p w x)) * h w x ∧
    star (z w x) = v.A.subtype (b w (Physical.kind pin p w x)) * star (h w x)

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)] in
theorem Tint.refl : Tint pin p v h h :=
  ⟨fun _ _ => 1,fun _ _ => 1,by simp⟩

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)] in
theorem Tint.of_units (a : Physical.Input ℂ D I)
    (ha : ∀ u t, Good v (a u t) ∧ Good v (star (a u t)))
    (he : ∀ u x, z u x = a u (Physical.kind pin p u x) * h u x) : Tint pin p v h z := by
  have mem : ∀ y : ℂ,Good v y → y ∈ v.A :=
    fun y hy => (v.A.valuation_le_one_iff _).mp hy.le
  refine ⟨fun u t => ⟨a u t,mem _ (ha u t).1⟩,fun u t => ⟨star (a u t),mem _ (ha u t).2⟩,?_⟩
  intro u x
  exact ⟨he u x,by rw [he,star_mul,mul_comm];rfl⟩

variable {Γ : Type} [_root_.Group Γ] {σ : C × Bool → Γ}
    {g : Physical.Group k (Γ × C) D} {w : Γ × C → D → ℝ}

theorem Tint.readable (hc : Tint pin p v h z)
    (hm : Realizes v h f d) (hu : Physical.profiles pin p f d)
    (hg : Physical.Respects (Regular.labels p Γ) g)
    (hw : Physical.Centered (Regular.labels p Γ) w)
    (hs : Physical.Safe (Regular.pinUp pin σ)
      (Many.Local.act (Regular.pinUp pin σ) g (Regular.copies Γ f)) w) :
    Readable pin v z (seats pin σ v g w) := by
  obtain ⟨a,b,e⟩ := hc
  have ha := ReplayOp.readable pin σ v hm hu hg hw hs
  refine ⟨ha.dual,ha.full,?_,ha.retained⟩
  intro u
  apply localAt
  intro t
  refine ⟨⟨rfl,?_⟩,arithmetic _ _⟩
  rw [system_iff,induced_arena]
  simp only [locations,position,induced_spot]
  let j := (t,u)
  let P := Regular.pinUp pin σ
  let q := fun i => p (Physical.edge pin u i)
  have h₁ : Local.Safe
      (Local.action (Local.plain (Physical.atVertex P g j)) (f u))
      (Physical.atWeight P w j) := by
    change Local.Safe (Local.action _ (Regular.copies Γ f j)) _
    rw [Physical.at_action]
    exact hs j
  have h₂ := Physical.profiles.dual _ _ (Physical.profiles.up pin p σ hu) hg hw hs j
  have hg' := Physical.at_respects P _ hg j
  have ht := (hm u).mask (a u ∘ Physical.kind pin p u) (b u ∘ Physical.kind pin p u)
  have he : (vecMulVec (z u) (star (z u))) =
      (fun x y => v.A.subtype (a u (Physical.kind pin p u x)) *
        (vecMulVec (h u) (star (h u))) x y * v.A.subtype (b u (Physical.kind pin p u y))) := by
    ext x y
    simp only [vecMulVec_apply,Pi.star_apply,(e u x).1,(e u y).2]
    ring
  rw [he]
  exact ht.localAt (h₁.mask (q := q) (fun i => (hg' i).1) (v.reduce ∘ a u))
    (h₂.mask (q := q) (fun i l m hn => ((hg' i).2 m l hn).symm) (v.reduce ∘ b u))

end ReplayOp
end Holant.Channel.Filtration
