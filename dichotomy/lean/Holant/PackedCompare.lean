import Holant.PackedIntegral
import Holant.ChannelFlagSmithCommon
import Holant.ChannelFlagGeometric

/-! Comparing a computed residue with an integral model over a coefficient ring. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Modular
open Integral Channel.Filtration
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}
    (T : Model F) (G : Instance F)
variable {T G} {k Ω A : Type} [Field k] [Finite k] [Field Ω] [Algebra k Ω]
    [Normal k Ω] [IsAlgClosed Ω] [CommRing A] {ρ : AdjoinRoot T.poly →+* k}
    {t : Physical.Input k D (ports G)}

theorem Reduced.compare_model (h : Reduced T ρ G t)
    (ι : A →+* ℂ) (φ : A →+* Ω) (b : AdjoinRoot T.poly →+* A)
    (hk : RingHom.ker ι ≤ RingHom.ker φ)
    (hι : ι.comp b = specialize T.α) (hφ : φ.comp b = (algebraMap k Ω).comp ρ)
    (Y : Packed.Tensor A (Many.Color G) D)
    (hy : ∀ p, Packed.equations (specialize T.α ∘ integral T G) p → MvPolynomial.eval (ι ∘ Y) p = 0)
    (hc : Packed.Closed (φ ∘ Y)) :
    Packed.Orbit (Packed.lift (algebraMap k Ω) (Physical.pack (Many.ends G) t)) (φ ∘ Y) := by
  let X := b ∘ integral T G
  have ex : ι ∘ X = specialize T.α ∘ integral T G :=
    funext fun x => RingHom.congr_fun hι (integral T G x)
  have er : φ ∘ X = Packed.lift (algebraMap k Ω) (packed T ρ G) := by
    rw [← integral_map T G ρ]
    exact funext fun x => RingHom.congr_fun hφ (integral T G x)
  refine Packed.compare_reduction ι φ X Y hk ?_ ?_ h.closed.geometric hc
  · rw [ex]
    exact hy
  rw [er]
  exact Packed.below_lift _ h.below

theorem Reduced.compare_minimum (h : Reduced T ρ G t) (R : Many.Representative G)
    (ι : A →+* ℂ) (φ : A →+* Ω) (b : AdjoinRoot T.poly →+* A)
    (hi : Function.Injective ι)
    (hι : ι.comp b = specialize T.α) (hφ : φ.comp b = (algebraMap k Ω).comp ρ)
    (Y : Packed.Tensor A (Many.Color G) D)
    (g : Packed.Orbit (Packed.ofOperator (scale T G • R.val)) (ι ∘ Y))
    (hc : Packed.Closed (φ ∘ Y)) :
    Packed.Orbit (Packed.lift (algebraMap k Ω) (Physical.pack (Many.ends G) t)) (φ ∘ Y) := by
  have hk : RingHom.ker ι ≤ RingHom.ker φ := by
    rw [(RingHom.injective_iff_ker_eq_bot ι).mp hi]
    exact bot_le
  apply h.compare_model ι φ b hk hι hφ Y _ hc
  intro p hp
  obtain ⟨a,ha⟩ := g
  rw [← ha,← Packed.ofOperator_act]
  rw [integral_complex] at hp
  exact Packed.equations_limit (Many.translate (scaled_limit T G R) a) p hp

end Holant.Oracle.Modular
