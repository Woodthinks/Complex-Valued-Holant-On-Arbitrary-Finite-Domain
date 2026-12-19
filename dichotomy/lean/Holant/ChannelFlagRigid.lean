import Holant.ChannelFlagScalar

/-!
# Termination criterion for the block group

A failed family of marked tests forces constant weights on each
incident block. If the scalar program also fails, every nonzero
coefficient has weight zero in every adapted chart. This gives
fixedness for all admissible splittings over the residue field.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration

open Module Finset
open scoped Classical

variable {K E W : Type} [Field K] {V : E → Type}
  [∀ e, AddCommGroup (V e)] [∀ e, Module K (V e)]

namespace Program

open Poly Oracle

variable (G : W → Patch K V)


variable [Fintype E]

def Rigid : Prop := (∀ y, admissible G y → ¬ Split G y) ∧
    ∀ w, Feasible (scalar G) w → ∀ u, present G u → sumAt G w u = 0

variable {G}

theorem Rigid.fixed (h : Rigid G) {y : Tuple K V} (hy : admissible G y)
    (v : W) (b : (G v).Chart) (t : (G v).Label) (r : (G v).Cell t)
    (hr : (G v).Enabled b t r) :
    Table.weight ((G v).pick t) (G v).dual (fun j => y ((G v).edge j)) b r = 0 := by
  obtain ⟨w,hw⟩ := scalar_heights (h.1 y hy)
  rw [scalar_weight hw]
  obtain ⟨s,hs,_⟩ := Table.contributing hr
  exact h.2 _ (scalar_feasible hy hw) _ ⟨s,hs⟩

variable [∀ e, Finite (V e)] [∀ e, FiniteDimensional K (V e)]
  [Fintype (Column G)]

theorem rigid_iff {f : Mark G → Column G → ℝ}
    (hf : ∀ a, Maximal (matrix G (pin G a)) (f a))
    {w : E → ℝ} (hw : Maximal (scalar G) w) :
    Rigid G ↔ (∀ a, ¬ Witness G a (f a)) ∧
      (∀ u, present G u → ¬ sumAt G w u < 0) := by
  constructor
  · intro h
    refine ⟨fun a ha => ?_,fun u hu => (h.2 _ hw.1 u hu).ge.not_gt⟩
    obtain ⟨hy,hs⟩ := witness_recover (hf a).1 ha
    exact h.1 _ hy hs
  · rintro ⟨h,g⟩
    constructor
    · intro y hy hs
      obtain ⟨a,ha⟩ := (decision f hf).mp ⟨y,hy,hs⟩
      exact h a ha
    · intro z hz u hu
      refine (scalar_iff.mp hz u hu).eq_or_lt.resolve_right fun hl => ?_
      exact g u hu ((remove_iff hw).mpr ⟨hu,z,hz,hl⟩).2

variable [Fintype (Place G)] [Fintype (Label G)]
  [DecidableEq (Place G)] [DecidableEq (Label G)]

/-- Rational solutions supplied by the ordinary LP procedure. All
orders of the finite column and row sets are allowed. -/
theorem run (s : LP.Solver) {n m q l : ℕ}
    (r : Place G ≃ Fin n) (c : Columns (Column G) (Place G) ≃ Fin m)
    (e : Label G ≃ Fin q) (d : Columns E (Label G) ≃ Fin l) :
    ∃ (z : Mark G → Fin m → ℚ) (t : Fin l → ℚ),
      (∀ a, s.solve (system (matrix G (pin G a)) r c) = some (z a)) ∧
      s.solve (system (scalar G) e d) = some t ∧
      (Rigid G ↔ (∀ a, ¬ Witness G a (lift (decode (z a ∘ c)))) ∧
        (∀ u, present G u → ¬ sumAt G (lift (decode (t ∘ d))) u < 0)) := by
  choose z hz hmax using fun a => Poly.solve s (matrix G (pin G a)) r c
  obtain ⟨t,ht,hm⟩ := Poly.solve s (scalar G) e d
  exact ⟨z,t,hz,ht,rigid_iff hmax hm⟩


end Program

end Holant.Channel.Filtration