import Holant.PackedCompare

/-! A zero minimum gives a zero output tensor in every residue field. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Modular
open Integral Channel.Filtration
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}
    (T : Model F) (G : Instance F)
variable {T G} {k : Type} [Field k] [Finite k] {ρ : AdjoinRoot T.poly →+* k}
    {t : Physical.Input k D (ports G)}

theorem Reduced.vanishing (h : Reduced T ρ G t)
    (R : Many.Representative G) (hr : R.val = 0) :
    Physical.pack (Many.ends G) t = 0 := by
  let Ω := AlgebraicClosure k
  let v := (algebraMap k Ω).comp ρ
  have o : Packed.Orbit
      (Packed.lift (algebraMap k Ω) (Physical.pack (Many.ends G) t)) 0 := by
    let y : Packed.Tensor (AdjoinRoot T.poly) (Many.Color G) D := 0
    have eo : v ∘ y = 0 := funext fun x => map_zero v
    rw [← eo]
    apply h.compare_minimum R (specialize T.α) v (RingHom.id _) (specialize_inj T)
      (RingHom.comp_id _) (RingHom.comp_id _)
    · rw [hr,smul_zero]
      have e : specialize T.α ∘ y = 0 := funext fun x => map_zero _
      rw [e]
      exact Packed.Orbit.refl _
    rw [eo]
    exact Packed.closed_zero
  obtain ⟨a,ha⟩ := o.symm
  rw [Packed.acts_zero] at ha
  funext i
  exact (algebraMap k Ω).injective ((congrFun ha i).symm.trans (map_zero _).symm)

theorem Reduced.nonzero (h : Reduced T ρ G t)
    (hn : Physical.pack (Many.ends G) t ≠ 0) (R : Many.Representative G) : R.val ≠ 0 :=
  fun e => hn (h.vanishing R e)

end Holant.Oracle.Modular
